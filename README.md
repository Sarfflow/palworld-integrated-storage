# IntegratedStorage for Palworld

**Author: Sarfflow** · Palworld 1.0 · a [UE4SS](https://github.com/UE4SS-RE/RE-UE4SS) C++ mod

Build and craft anywhere in your guild using materials stored in **any** of your guild's
base camps — not just the camp you're standing in. Vanilla Palworld only lets a camp use its
own local storage; this mod pools every same-guild camp's storage so the whole guild's
materials are available at every camp, including brand-new empty ones.

- Build & craft menus show your real pooled guild totals for each material.
- Recipes your guild genuinely lacks stay greyed/red, just like vanilla.
- The server stays authoritative — it consumes the real materials from wherever they are.
- Native `ItemStackInfo` is **never** mutated, so native Quick Stack and the Item Retrieval
  Device keep working normally.

**Compatibility for this branch:** Test4 targets the Windows Steam client executable
with PE timestamp `0x6b20e3db` and image size `0x09c95000`. The co-op test used a player-hosted
world. Other executables, including the dedicated server, need separate verification.
The mod skips initialization if the executable or any required entry bytes differ.

> This repository is the **source**. Most players just install the prebuilt Windows binary from
> wherever they got the mod. The source is here for people who want to read it, build it
> themselves, or **port it to another platform** (see [Porting](#porting-to-other-platforms-eg-macos-arm64)).

---

## Install (Windows, prebuilt)

The mod is a standard UE4SS C++ mod. Layout (see [`dist/`](dist/)):

```
<UE4SS Mods dir>/
└── ModIntegratedStorageCpp/
    ├── enabled.txt          (empty file — presence enables the mod)
    ├── config.txt           (optional; see below)
    └── dlls/
        └── main.dll         (the compiled mod — you build this, see below)
```

Install the **same** mod folder on both the server and every client. On a dedicated server the
mod does the authoritative cross-registration and consumption; on a remote client it handles the
display and the client-side craft/build gate.

### config.txt

All keys are optional; each falls back to a built-in default if absent. See
[`dist/ModIntegratedStorageCpp/config.txt`](dist/ModIntegratedStorageCpp/config.txt).

| key | default | meaning |
|---|---|---|
| `verbose` | `true` | detailed `[ISGATE]` diagnostics in `UE4SS.log`. Set `false` once things work. |
| `reconcile_interval_ms` | `8000` | (server/host) how often to re-scan guild chests and re-apply the merge. Min 500. |
| `isi_refresh_ms` | `1500` | reserved / kept for config compatibility. |

---

## How it works

Before installing hooks, the mod checks the PE header and the first 24 bytes at
seven hook targets and two inventory helpers. A game update or another mod changing
one of those entries may trigger an `unsupported game build or modified entry point`
message in `UE4SS.log`.

- **Host** — the host associates storage with its guild and camp. During material
  queries and consumption, the storage filter includes chests from other camps in
  that guild. The game handles the actual deduction on the host.
- **Joining player** — the game can expose several inventories. The client matches
  secondary container IDs against the list the game passes to each catalog or
  placement scan. It temporarily appends the remote material slots to a matching
  container and restores its original slots when the scan returns. Without a
  match, the scan proceeds unchanged.
- **First menu after joining** — a player may spawn inside a camp before the
  entry event fires. The client requests materials as soon as it can identify a
  camp and schedules a second request ten seconds later. Both requests share
  the existing three-second throttle and five-second reply timeout with camp
  and menu events. A world change resets the schedule.

### Checking co-op building

1. Put a building's required material in a normal chest at camp A. Leave the joining
   player's inventory and camp B short of that material. Use camps in the same guild.
2. Join at camp B. Check the first build menu, select the building and place it.
   Check the quantity removed from camp A, then repeat with insufficient stock.
3. Leave and rejoin. With `verbose = true`, compare `prefetch`, `poolBefore`, `catalog`
   and `placement` in the client's `[ISGATE]` logs. A reply alone only confirms delivery.

The heavy lifting is a single file: [`src/dllmain.cpp`](src/dllmain.cpp). It is thoroughly
commented — start at the top-of-file architecture block and the `on_update` / `install` methods.

---

## Building (Windows)

This mod builds inside a UE4SS custom-mods tree; it is **not** standalone.

**Dependencies (all provided by the UE4SS source tree):**
- The UE4SS C++ mod SDK (`Mod/CppUserModBase.hpp`, `Unreal/*`, `DynamicOutput/*`).
- **PolyHook2** (`polyhook2/Detour/x64Detour.hpp`) — used for the trampoline detours. UE4SS already
  vendors it; the mod links it via `add_packages("polyhook_2")`.

**Steps:**
1. Clone/build [RE-UE4SS](https://github.com/UE4SS-RE/RE-UE4SS) and set up its xmake build.
2. Drop this mod into the tree as a C++ mod target, e.g. copy `src/` to
   `cppmods/ModIntegratedStorageCpp/` (the target name in [`src/xmake.lua`](src/xmake.lua) is
   `ModIntegratedStorageCpp`) and register it the way RE-UE4SS registers its own cppmods.
3. `xmake build ModIntegratedStorageCpp`.
4. Copy the resulting DLL to `.../Mods/ModIntegratedStorageCpp/dlls/main.dll`.

The build target is Win64 / MSVC.

---

## Porting to other platforms (e.g. macOS arm64)

The macOS UE4SS port loads C++ mods from `ModName/dlls/main.dylib` and exports the same API
(`CppUserModBase`, `start_mod`, …), so the mod *structure* carries over. The retarget is not a
pure recompile, though — here's an honest map of what ports cleanly vs. what needs real work,
roughly in increasing difficulty:

1. **UE4SS reflection:** role detection, camp entry and exit events and the
   request/reply channel use reflection. Both the host and client also depend on
   native hooks and game-specific field offsets.

2. **Compiler/OS shims (mechanical):**
   - `<Windows.h>` + `GetModuleFileNameW`/`MAX_PATH` (used only to find `config.txt` next to the
     DLL) → locate the module path via `dladdr`, or drop config parsing and hardcode defaults.
   - `GetTickCount64()` → `std::chrono::steady_clock`.
   - SEH (`__try/__except`, `__try/__finally`) guards the container reads and *guarantees* the
     borrowed container is restored even if the native scan faults. clang has no SEH — use an RAII
     scope-guard (restore in a destructor) for the normal + C++-exception paths; the hardware-fault
     case is a defensive extra you can live without on a healthy client.

3. **String width (subtle — read this):** the code reads UE strings/`FName`/`FGuid` bytes through
   `wchar_t*`. On Windows `wchar_t` is 16-bit, which matches UE's UTF-16 `TCHAR`. On macOS/Linux
   **`wchar_t` is 32-bit** and will mis-read every string. Use UE's `TCHAR` / `char16_t` / the
   `RC::CharType` typedef (and `FString`/`FName` APIs) instead of raw `wchar_t` for those reads.

4. **Native code:** re-identify the seven hook sites, two inventory helpers and
   structure offsets on the target platform. The current PE checks and x86-64
   entry bytes apply only to the Windows build described above.

If you get the reflection + transport half compiling and want help with the RE half, open an issue
with your `UE4SS.log` (client and server) and what you're seeing.

---

## License

[MIT](LICENSE). Do what you like; attribution appreciated.
