# Seven-tile symmetric row cursor, central in-place message origin, and 695-word ragged core

`Certificate submission 69353 835988645 91284`: **836,079,929 cycles × 69,353 bytes = 57,984,651,315,937**.

Relative to `cf25be7` (`835,999,769` commit cycles, `91,284` opening cycles, `69,353` proof bytes; product `57,985,422,798,709`):

- **Seven-tile symmetric `.rows` period (`G = 7`, `-11,096` commitment cycles):**
  Replacing the staggered 5-tile row phase (`26` `x24` bumps per `126`-tile period with an asymmetric `j = 125` turn branch) with a uniform 7-tile phase `rowPhase j = (j + 3) % 7` divides `126` evenly (`126 / 7 = 18` bumps per period across `1,387` periods, saving `8 × 1,387 = 11,096` commitment cycles and eliminating the `j = 125` special-case turn branch). Using the symmetric entry pair `{5640, 6408}` around `6024` (`Δ = 384`, `rowStart t = rowOrigin t + 32520`) unifies all `7` phases into a single `975`-action, `1,003`-instruction `D2CoreFull` plan preserving all `15/15` in-place binary parents and `64/64` in-place leaves.
- **Central in-place message origin (`origin .x23 = ⟨.msg, 12864⟩`, `-1` header cycle):**
  Shifting `x23` from `12,352` (`first 48`, non-in-place) to `12,864` (`first 50`, `50 % 6 = 2` even in-place ender) unlocks the `imm = 0` immediate port as a terminal in-place start, yielding `64` independent 1-instruction message starts (`32` `.ptr .x23` + `32` `.index .x23` across `16` `0 mod 256` registers) and allowing `setupOps` to synthesize all `24` invariant registers plus `x24, x28, x29` from a single `17,664` additive seed in `34` instructions instead of `35`.
- **Three-clear `695`-instruction `D2CoreRagged` (`n = 64`, `-27` net suffix cycles):**
  Under `ORIGIN_12864`, all `43` ragged message chains launch in `1` instruction each and `parent 2 5` / `parent 4 1` share `[mem 384, mem 416 = 0, mem 448 = 0]` with a single `mem 416` clear (`3` clears total vs `4`), shrinking `raggedCore` from `723` to `695` instructions (`-28` words; `-27` net cycles including the 1-word `JAL` trampoline at `210043 -> 210060`).

Total commitment reduction: `1 + 11,096 + 27 = 11,124` cycles (`835,999,769 -> 835,988,645`), saving `771,482,772` product units with no change to the checker, opening program, proof size, public query count, or security assumptions.
