module

public import CriticalCollapse.Proofs.CextO2.CentreTrace
public import CriticalCollapse.Proofs.CextO2.AwayHolder

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt CextO CtxHol ZClass DoubleNull
open scoped ENNReal

/-- Graph node CTX-STRIP, coordinate conversion on the old triangle
(719): the two pure second null partials are the
exact inverse linear combinations of the canonical rho-t second partials.
Schwarz commutation is justified on the closed carrier. -/
theorem null_second_pullback_formula {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    let S := rhoTDomain D
    let F := pullbackRhoT f
    let q := rhoTMap p
    partialU D (partialU D f) p =
      (secondPartials S F 0 q+secondPartials S F 2 q-2*secondPartials S F 1 q)/4 ∧
    partialV D (partialV D f) p =
      (secondPartials S F 0 q+secondPartials S F 2 q+2*secondPartials S F 1 q)/4 := by
  dsimp only
  have hq : rhoTMap p ∈ rhoTDomain D := by
    change rhoTInv (rhoTMap p) ∈ D
    rw [rhoTInv_rhoTMap]
    exact hp
  have hrr := partialU_partialU_pullbackRhoT hD hf hq
  have htt := partialV_partialV_pullbackRhoT hD hf hq
  have hrt := ctxHol_rho_t_mixed hD hf hq
  have hcomm := partialU_partialV_comm hf hD hp (hint hp)
  simp only [rhoTInv_rhoTMap] at hrr htt hrt
  simp [secondPartials]
  constructor <;> nlinarith

/-- Graph node CTX-STRIP, weighted-to-unweighted old-triangle bound
: each scalar top partial has an ordinary alpha Holder
bound on every subset at rho>=rho0, with the exact source coefficient. -/
theorem topTwo_scalar_holder_away {D A : Set (ℝ × ℝ)} {ω r φ : ℝ × ℝ → ℝ}
    {α ρ₀ C : ℝ} (hAD : A ⊆ D) (hρ₀ : 0 < ρ₀) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hρ : ∀ x ∈ A, ρ₀ ≤ x.1) (hC : 0 ≤ C)
    (hTop : topTwo α D ω r φ ≤ ENNReal.ofReal C) (i : Fin 3) :
    holderSemi α A (secondPartials D φ i) ≤
      ENNReal.ofReal ((ρ₀^(-(1/2:ℝ))+4*ρ₀^(-α))*C) := by
  have hZ : zSemi α A (secondPartials D φ i) ≤ ENNReal.ofReal C :=
    (zSemi_mono_congr hAD (fun _ _ => rfl) α).trans ((topTwo_z_component_le i).trans hTop)
  have hS : supNorm A (secondPartials D φ i) ≤ ENNReal.ofReal C :=
    supNorm_le_ofReal (fun _ hp => abs_secondPhi_le_topTwo hC hTop (hAD hp) i)
  calc holderSemi α A (secondPartials D φ i) ≤
      ENNReal.ofReal (ρ₀^(-(1/2:ℝ)))*zSemi α A (secondPartials D φ i)+
      ENNReal.ofReal (4*ρ₀^(-α))*supNorm A (secondPartials D φ i) :=
        holderSemi_le_zSemi_away hρ₀ hα0 hα1 hρ
    _ ≤ ENNReal.ofReal (ρ₀^(-(1/2:ℝ)))*ENNReal.ofReal C+
        ENNReal.ofReal (4*ρ₀^(-α))*ENNReal.ofReal C := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Graph node CTX-STRIP, old-edge coordinate conversion
: canonical rho-t pair bounds transfer to both pure
null second derivatives without increasing the real pairwise bound. -/
theorem null_second_pair_bound {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hint : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 2 f D) {p q : ℝ × ℝ} (hp : p ∈ D) (hq : q ∈ D) {B : ℝ}
    (hB : ∀ i : Fin 3,
      |secondPartials (rhoTDomain D) (pullbackRhoT f) i (rhoTMap p)-
        secondPartials (rhoTDomain D) (pullbackRhoT f) i (rhoTMap q)| ≤ B) :
    |partialU D (partialU D f) p-partialU D (partialU D f) q| ≤ B ∧
    |partialV D (partialV D f) p-partialV D (partialV D f) q| ≤ B := by
  obtain ⟨hpu,hpv⟩ := null_second_pullback_formula hD hint hf hp
  obtain ⟨hqu,hqv⟩ := null_second_pullback_formula hD hint hf hq
  have h0 := abs_le.mp (hB 0)
  have h1 := abs_le.mp (hB 1)
  have h2 := abs_le.mp (hB 2)
  rw [hpu,hpv,hqu,hqv]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

end CriticalCollapse.CextO2
