module

public import CriticalCollapse.Proofs.RiEps.FrameActualBounds
public import CriticalCollapse.Proofs.RiEps.FrameScaling
public import CriticalCollapse.Proofs.RiEps.BondiImageInterior

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): actual classical
Bondi fields and every coordinate C3 weight follow from a common
ordered frame majorant for the three physical fields. The half-gammabar
coefficient derivatives, image geometry, and all coordinate corrections
are derived internally. This conversion component still requires the
frame majorant to be instantiated from complete HU/BC3 suppliers. -/
theorem bondiCoordinates_from_frameMajorant (C : ℝ) (hC : 1 ≤ C) :
    ∀ {D : Set (ℝ × ℝ)} {Lambda : ℝ} {O r phi : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → IsCompact D →
      (∀ u : ℝ, ({v : ℝ | (u,v) ∈ D}).OrdConnected) →
      D ⊆ closure (interior D) → (∀ p ∈ D, 0 < partialV D r p) →
      let chart := Gt36.bondiMap r
      let BE := chart '' D
      let inv := Function.invFunOn chart D
      let phiB := fun q => phi (inv q)
      let gammaB := fun q => O (inv q)/partialV D r (inv q)
      let barB := fun q => -2*partialU D r (inv q)
      let N := fun f q => BondiConv2.bondiN BE (barB q) f q
      ∀ p ∈ D, |partialU D r p| ≤ 3/4 → ∀ {U X s : ℝ},
      0 < U → U ≤ 1 → 1 ≤ X → 0 ≤ s →
      (∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)),
        ∀ a j : ℕ, a+j ≤ 3 →
          |((partialV BE)^[a] (N^[j] f)) (chart p)| ≤ C*U^(-3:ℝ)*X^(s+3)) →
      (∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)), ContDiffOn ℝ 3 f BE) ∧
      (∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)),
        ∀ a j : ℕ, a+j ≤ 3 →
          |((partialV BE)^[a] (N^[j] f)) (chart p)| ≤
            (64*C^3)*U^(-9:ℝ)*X^(3*s+9) ∧
          |((partialV BE)^[a] ((partialU BE)^[j] f)) (chart p)| ≤
            (64*C^3)*U^(-9:ℝ)*X^(3*s+9)) := by
  intro D Lambda O r phi hs hcompact hsections hclosure hP
    chart BE inv phiB gammaB barB N p hp hQ U X s hU hU1 hX hS hframe
  obtain ⟨hbij,hBE,hphi,hgamma,hbar,_⟩ :=
    bondiC3_orderedRegularity_of_solution hs hcompact hsections hP
  have hBEclosure : BE ⊆ closure (interior BE) :=
    bondiImage_subset_closure_interior hclosure
      (hs.2.2.2.1.of_le (by norm_num)) (fun q hq => (hP q hq).ne')
  have hpoint : chart p ∈ BE := mem_image_of_mem chart hp
  have hinv : inv (chart p) = p := hbij.2.1.leftInvOn_invFunOn hp
  let b := fun q => (1/2:ℝ)*barB q
  have hb : ContDiffOn ℝ 2 b BE := contDiffOn_const.mul
    (show ContDiffOn ℝ 2 barB BE from hbar.of_le (by norm_num))
  have hb0 : |b (chart p)| ≤ 1 := by
    change |(1/2:ℝ)*(-2*partialU D r (inv (chart p)))| ≤ 1
    rw [hinv,show (1/2:ℝ)*(-2*partialU D r p) = -partialU D r p by ring,abs_neg]
    exact hQ.trans (by norm_num)
  let M := C*U^(-3:ℝ)*X^(s+3)
  have hUinv : 1 ≤ U^(-3:ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hU hU1
      (show (-3:ℝ) ≤ 0 by norm_num)
  have hXp : 1 ≤ X^(s+3) := Real.one_le_rpow hX (by linarith only [hS])
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hUinv) hXp
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hcoeff : ∀ a j : ℕ, a+j ≤ 2 → 0 < a+j →
      |((partialV BE)^[a] (N^[j] b)) (chart p)| ≤ M := by
    intro a j haj _
    have He := bondiFrame_ordered_const_mul (b := b) (f := barB) hBE
      (c := (1/2:ℝ)) (by norm_num) a j hpoint
    change ((partialV BE)^[a] (N^[j] b)) (chart p) =
      (1/2:ℝ)*((partialV BE)^[a] (N^[j] barB)) (chart p) at He
    rw [He,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have H := hframe barB (by simp) a j (by omega)
    change |((partialV BE)^[a] (N^[j] barB)) (chart p)| ≤ M at H
    nlinarith only [H,hM0]
  have hreg : ∀ f ∈ ({phiB,gammaB,barB} : Set (ℝ × ℝ → ℝ)), ContDiffOn ℝ 3 f BE := by
    intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact hphi
    · exact hgamma
    · exact hbar
  refine ⟨hreg,?_⟩
  intro f hf a j haj
  have H := bondiFrame_actual_coordinate_weighted C hC hBE hBEclosure hb (hreg f hf)
    hpoint hU hU1 hX hS hb0 hcoeff (hframe f hf) a j haj
  have hM2 : M ≤ M^2 := by nlinarith only [mul_nonneg hM0 (sub_nonneg.mpr hM)]
  have hM3 : M^2 ≤ M^3 := by
    nlinarith only [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hM)]
  have hFrame : |((partialV BE)^[a] (N^[j] f)) (chart p)| ≤ 64*M^3 := by
    have Hf := hframe f hf a j haj
    change |((partialV BE)^[a] (N^[j] f)) (chart p)| ≤ M at Hf
    exact Hf.trans (by nlinarith only [hM2,hM3,show 0 ≤ M^3 by positivity])
  refine ⟨?_,H⟩
  calc
    _ ≤ 64*M^3 := hFrame
    _ = (64*C^3)*U^(-9:ℝ)*X^(3*s+9) := by
      rw [bondiFrame_cubic_weight hU (lt_of_lt_of_le (by norm_num) hX)]
      ring

end CriticalCollapse.RiEps
