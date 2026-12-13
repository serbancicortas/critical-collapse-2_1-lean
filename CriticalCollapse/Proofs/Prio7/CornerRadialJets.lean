module

public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull BdBondi

/-- RR-65-6 (BDFAM-CLOSE §2.5). Within-domain Bondi operators commute
with restriction to a domain of unique differentiation, including a corner
where the outgoing fibre may be a singleton. -/
theorem rr656_radialIterate_restrict {B E : Set (ℝ × ℝ)} {r F f : ℝ × ℝ → ℝ}
    (hBE : B ⊆ E) (hB : UniqueDiffOn ℝ B) (hE : UniqueDiffOn ℝ E)
    (hv : ∀ p ∈ E, partialV E r p ≠ 0) (j : ℕ)
    (hr : ContDiffOn ℝ (j+1 : ℕ) r E) (hf : ContDiffOn ℝ j f E)
    (hF : EqOn F f B) :
    EqOn ((radial B r)^[j] F) ((radial E r)^[j] f) B := by
  induction j generalizing f F with
  | zero => exact hF
  | succ j ih =>
    have hr1 := hr.differentiableOn (by simp)
    have hf1 := hf.differentiableOn (by simp)
    have hF' : EqOn (radial B r F) (radial E r f) B := by
      intro p hp
      unfold radial
      rw [partialV_congr hF hp,Model2.partialV_subset hBE hB hp (hf1 p (hBE hp)),
        Model2.partialV_subset hBE hB hp (hr1 p (hBE hp))]
    have hReg : ContDiffOn ℝ j (radial E r f) E :=
      RiiEps.radial_operator_contDiffOn hE (hr.of_le (by exact_mod_cast Nat.le_succ (j+1))) hf hv
    simpa only [Function.iterate_succ_apply] using
      ih (hr.of_le (by exact_mod_cast Nat.le_succ (j+1))) hReg hF'

/-- RR-65-6 (arXiv v1 L.955 and BDFAM-CLOSE §2.5). Outgoing covariance
of the iterated within-domain Bondi operator. Each outgoing Jacobian
cancels between the differentiated field and the area radius. -/
theorem rr656_radialIterate_reparam {B D : Set (ℝ × ℝ)} {I J K : Set ℝ}
    {χ χi : ℝ → ℝ} {r R f F : ℝ × ℝ → ℝ}
    (hB : UniqueDiffOn ℝ B) (C : IsNullReparam 4 id id χ χi I I J K B D)
    (hr : ∀ p ∈ B, R (p.1,χ p.2) = r p)
    (hv : ∀ p ∈ B, partialV B r p ≠ 0) (j : ℕ)
    (hrc : ContDiffOn ℝ (j+1 : ℕ) r B) (hf : ContDiffOn ℝ j f B)
    (hF : ∀ p ∈ B, F (p.1,χ p.2) = f p) :
    ∀ p ∈ B, (radial D R)^[j] F (p.1,χ p.2) = (radial B r)^[j] f p := by
  induction j generalizing f F with
  | zero => exact hF
  | succ j ih =>
    have hR := hrc.of_le (show (1 : WithTop ℕ∞) ≤ (j+1+1 : ℕ) by exact_mod_cast (by omega : 1 ≤ j+1+1))
    have hF₁ := hf.of_le (show (1 : WithTop ℕ∞) ≤ (j+1 : ℕ) by exact_mod_cast (by omega : 1 ≤ j+1))
    have hF' : ∀ p ∈ B, radial D R F (p.1,χ p.2) = radial B r f p := by
      intro p hp
      have hR' := (partials_r_of_reparam (k := 3) C (by norm_num) hB hR hr hp).2
      have hF'' := (partials_r_of_reparam (k := 3) C (by norm_num) hB hF₁ hF hp).2
      have hJ := (C.hg.symm.derivWithin_pos (by norm_num) (C.hg.mapsTo (C.sub hp).2)).ne'
      unfold radial
      simp only [id_eq] at hR' hF''
      rw [hR',hF'']
      exact mul_div_mul_left _ _ hJ
    have hReg : ContDiffOn ℝ j (radial B r f) B :=
      RiiEps.radial_operator_contDiffOn hB (hrc.of_le (by exact_mod_cast Nat.le_succ (j+1))) hf hv
    intro p hp
    simpa only [Function.iterate_succ_apply] using
      ih (hrc.of_le (by exact_mod_cast Nat.le_succ (j+1))) hReg hF' p hp

end CriticalCollapse.Prio7
