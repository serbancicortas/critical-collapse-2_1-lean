module

public import CriticalCollapse.Proofs.Pers259.NearDatum

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 BdBondi DoubleNull YClass Pers251
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open, O1: 𝒴 membership
only depends on the datum on its closed source interval. -/
theorem memY_congr {α L : ℝ} {f g : ℝ → ℝ} (hf : MemY α L f)
    (he : EqOn g f (Icc 0 L)) : MemY α L g := by
  refine ⟨hf.1.congr he,?_⟩
  apply hf.2.mono
  rintro q ⟨x,y,hx,hxL,hy,hyL,hxy,hsmall,hq⟩
  refine ⟨x,y,hx,hxL,hy,hyL,hxy,hsmall,?_⟩
  rwa [iteratedDerivWithin_congr he ⟨hx.le,hxL⟩,
    iteratedDerivWithin_congr he ⟨hy,hyL⟩] at hq

/-- Graph node GT-CT-PERS-L#J-open, O1: a positive C³
radius parametrisation with the source two-sided slope bound carries a 𝒴 datum to area radius.
The inverse is taken on its closed interval, including its one-sided endpoint derivatives. -/
theorem memY_inverse_radius {α K L : ℝ} {χ f : ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hK : 0 < K) (hL : 0 < L)
    (hχ : ContDiffOn ℝ 3 χ (Icc 0 L)) (hχ0 : χ 0 = 0)
    (hχ' : ∀ x ∈ Icc 0 L, K⁻¹ ≤ derivWithin χ (Icc 0 L) x ∧
      derivWithin χ (Icc 0 L) x ≤ K) (hf : MemY α L f) :
    MemY α (χ L) (f ∘ Function.invFunOn χ (Icc 0 L)) := by
  let h := Function.invFunOn χ (Icc 0 L)
  have hpos : ∀ x ∈ Icc 0 L, 0 < derivWithin χ (Icc 0 L) x :=
    fun x hx => (inv_pos.mpr hK).trans_le (hχ' x hx).1
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc (0:ℝ) L).Nontrivial from ⟨0,⟨le_rfl,hL.le⟩,L,⟨hL.le,le_rfl⟩,ne_of_lt hL⟩)
    hχ (by norm_num) hpos
  have himg : χ '' Icc (0:ℝ) L = Icc 0 (χ L) := by
    simpa only [hχ0] using hχ.continuousOn.image_Icc_of_monotoneOn hL.le hd.strictMonoOn.monotoneOn
  have hd' : IsIncrDiffeoOn 3 χ h (Icc 0 L) (Icc 0 (χ L)) := by
    simpa only [himg] using hd
  have h0 : h 0 = 0 := by
    have hh := hd'.leftInvOn (show (0:ℝ) ∈ Icc 0 L from ⟨le_rfl,hL.le⟩)
    rwa [hχ0] at hh
  have hEnd : h (χ L) = L := hd'.leftInvOn ⟨hL.le,le_rfl⟩
  have hR : 0 < χ L := by
    have hh := hd'.strictMonoOn (show (0:ℝ) ∈ Icc 0 L from ⟨le_rfl,hL.le⟩) ⟨hL.le,le_rfl⟩ hL
    rwa [hχ0] at hh
  have hh' : ∀ y ∈ Icc 0 (χ L), K⁻¹ ≤ derivWithin h (Icc 0 (χ L)) y ∧
      derivWithin h (Icc 0 (χ L)) y ≤ K := by
    intro y hy
    rw [hd'.derivWithin_inv_eq (by norm_num) hy]
    have hx := hd'.mapsTo_inv hy
    exact ⟨inv_anti₀ (hpos _ hx) (hχ' _ hx).2,
      by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hK) (hχ' _ hx).1⟩
  have hKK : K⁻¹ ≤ K := (hh' 0 ⟨le_rfl,hR.le⟩).1.trans (hh' 0 ⟨le_rfl,hR.le⟩).2
  have hf' : MemY α (h (χ L)) f := by rwa [hEnd]
  exact (Centre.gtCtY2_generalC hα (inv_pos.mpr hK) hKK hR hd'.contDiffOn_inv h0 hh'
    (le_refl (ckNorm 3 (χ L) h)) hf').1

end CriticalCollapse.Pers259
