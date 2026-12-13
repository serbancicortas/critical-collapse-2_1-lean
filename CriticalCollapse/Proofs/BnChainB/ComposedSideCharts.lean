module

public import CriticalCollapse.Proofs.BnChainA.CoordinateFamilyJets
public import CriticalCollapse.Proofs.BnChainB.Chart
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function DoubleNull
open scoped ContDiff

private theorem fourth_composition_bound {I J : Set ℝ} {f g : ℝ → ℝ}
    {K : ℝ} (hK : 1 ≤ K) (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J)
    (hf : ContDiffOn ℝ 4 f I) (hg : ContDiffOn ℝ 4 g J) (hmap : MapsTo f I J)
    (hfB : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ x ∈ I, |iteratedDerivWithin j f I x| ≤ K)
    (hgB : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ y ∈ J, |iteratedDerivWithin j g J y| ≤ K)
    (j : ℕ) (hj : 1 ≤ j) (h4 : j ≤ 4) (x : ℝ) (hx : x ∈ I) :
    |iteratedDerivWithin j (g ∘ f) I x| ≤ 24*K^5 := by
  let g₀ := fun y => -g (f x) + g y
  have hg₀ : ContDiffOn ℝ 4 g₀ J := contDiffOn_const.add hg
  have houter (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i g₀ J (f x)‖ ≤ K := by
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]
    obtain rfl | hpos := i.eq_zero_or_pos
    · simp [g₀, show 0 ≤ K by linarith]
    · rw [show iteratedDerivWithin i g₀ J (f x) = iteratedDerivWithin i g J (f x) from
        iteratedDerivWithin_const_add hpos _]
      exact hgB i hpos (hi.trans h4) (f x) (hmap hx)
  have hinner (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i f I x‖ ≤ K^i := by
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]
    exact (hfB i hi (hij.trans h4) x hx).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hK hi)
  have hb := norm_iteratedFDerivWithin_comp_le hg₀ hf
    (show (j : ℕ∞ω) ≤ 4 by exact_mod_cast h4) hJ hI hmap hx houter hinner
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs] at hb
  change |iteratedDerivWithin j (fun y => -g (f x) + (g ∘ f) y) I x| ≤ _ at hb
  rw [iteratedDerivWithin_const_add hj] at hb
  have hfact : (j.factorial : ℝ) ≤ 24 := by
    have hf := Nat.factorial_le h4
    norm_num at hf
    exact_mod_cast hf
  have hpow := pow_le_pow_right₀ hK h4
  calc
    _ ≤ (j.factorial : ℝ)*K*K^j := hb
    _ ≤ 24*K*K^4 := by gcongr
    _ = 24*K^5 := by ring

/-- Graph node BNCD-CH (BNCD-CLOSE §3.5, L.147–151).
Compose two increasing closed-side charts with controlled fourth jets.
The composite and its inverse share a bound chosen from the two input
bounds, and the full logarithmic Jacobian has three controlled jets. -/
theorem bncdCH_composed_closed_side (K : ℝ) (hK : 1 ≤ K) :
    ∃ B ≥ 1, ∃ L > 0,
    ∀ (I J S : Set ℝ) (f fi g gi : ℝ → ℝ),
      IsIncrDiffeoOn 4 f fi I J → IsIncrDiffeoOn 4 g gi J S →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        (∀ x ∈ I, |iteratedDerivWithin j f I x| ≤ K) ∧
        (∀ y ∈ J, |iteratedDerivWithin j fi J y| ≤ K) ∧
        (∀ y ∈ J, |iteratedDerivWithin j g J y| ≤ K) ∧
        (∀ z ∈ S, |iteratedDerivWithin j gi S z| ≤ K)) →
      (∀ x ∈ I, K⁻¹ ≤ derivWithin f I x) →
      (∀ y ∈ J, K⁻¹ ≤ derivWithin g J y) →
      IsIncrDiffeoOn 4 (g ∘ f) (fi ∘ gi) I S ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        (∀ x ∈ I, |iteratedDerivWithin j (g ∘ f) I x| ≤ B) ∧
        (∀ z ∈ S, |iteratedDerivWithin j (fi ∘ gi) S z| ≤ B)) ∧
      (∀ x ∈ I, B⁻¹ ≤ derivWithin (g ∘ f) I x) ∧
      ContDiffOn ℝ 3 (fun x => Real.log (derivWithin (g ∘ f) I x)) I ∧
      (∀ j : ℕ, j ≤ 3 → ∀ x ∈ I,
        |iteratedDerivWithin j (fun y => Real.log (derivWithin (g ∘ f) I y)) I x| ≤ L) := by
  let B := 24*K^5
  have h2 : K^2 ≤ B := by
    have hpow := pow_le_pow_right₀ hK (by norm_num : (2:ℕ) ≤ 5)
    exact hpow.trans (by dsimp [B]; nlinarith only [show 0 ≤ K^5 by positivity])
  have hB : 1 ≤ B := (one_le_pow₀ hK).trans h2
  obtain ⟨L,hL,hLog⟩ := bncdCH_log_jacobian B hB
  refine ⟨B,hB,L,hL,?_⟩
  intro I J S f fi g gi hf hg hJet hDf hDg
  have hd := BnChainA.bnc01_diffeomorphism_comp hf hg
  have hfwd j hj hj4 x hx : |iteratedDerivWithin j (g ∘ f) I x| ≤ B :=
    fourth_composition_bound hK hf.uniqueDiffOn hg.uniqueDiffOn hf.contDiffOn hg.contDiffOn
      hf.mapsTo (fun k hk hk4 => (hJet k hk hk4).1)
      (fun k hk hk4 => (hJet k hk hk4).2.2.1) j hj hj4 x hx
  have hinv j hj hj4 z hz : |iteratedDerivWithin j (fi ∘ gi) S z| ≤ B :=
    fourth_composition_bound hK hg.uniqueDiffOn' hf.uniqueDiffOn' hg.contDiffOn_inv hf.contDiffOn_inv
      hg.mapsTo_inv (fun k hk hk4 => (hJet k hk hk4).2.2.2)
      (fun k hk hk4 => (hJet k hk hk4).2.1) j hj hj4 z hz
  have hlo (x : ℝ) (hx : x ∈ I) : B⁻¹ ≤ derivWithin (g ∘ f) I x := by
    have hfd := (hf.contDiffOn.differentiableOn (by norm_num) x hx).hasDerivWithinAt
    have hgd := (hg.contDiffOn.differentiableOn (by norm_num) (f x) (hf.mapsTo hx)).hasDerivWithinAt
    rw [(hgd.comp x hfd hf.mapsTo).derivWithin (hf.uniqueDiffOn x hx)]
    have hk0 : 0 < K := by linarith
    calc
      B⁻¹ ≤ (K^2)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).2 h2
      _ = K⁻¹*K⁻¹ := by rw [← inv_pow, pow_two]
      _ ≤ _ := mul_le_mul (hDg (f x) (hf.mapsTo hx)) (hDf x hx)
        (by positivity) (by linarith [hDg (f x) (hf.mapsTo hx), inv_pos.mpr hk0])
  exact ⟨hd,fun j hj hj4 => ⟨hfwd j hj hj4,hinv j hj hj4⟩,hlo,
    hLog I hf.uniqueDiffOn (g ∘ f) hd.contDiffOn hfwd hlo⟩

end CriticalCollapse.BnChainB
