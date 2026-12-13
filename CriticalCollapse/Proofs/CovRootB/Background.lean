module

public import CriticalCollapse.Proofs.CovRootB.Kappa
public import CriticalCollapse.Proofs.CovRootB.CutoffAssembly
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.B0.Mono
public import CriticalCollapse.Model.IsDoubleNullSolution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Elem B0

/-- Graph node COV-KAPPA (COVERING L.261): the closed epsilon range includes
its upper endpoint, so the prescribed cone belongs to the fixed background
also when epsilon equals eps1. -/
theorem covKappa_closedCone {uIn ep : ℝ} (huIn : uIn < 0) (huIn1 : -1 < uIn)
    (hep : 0 < ep) (heple : ep ≤ Elem.eps1 uIn) :
    uIn ≤ Elem.uEps ep ∧ Elem.uEps ep < 0 := by
  have huabs : 0 < |uIn| := abs_pos.mpr huIn.ne
  have huabs1 : |uIn| < 1 := by rw [abs_of_neg huIn]; linarith
  have hL : 0 < Real.logb 2 (1 / |uIn|) :=
    Real.logb_pos (by norm_num) ((one_lt_div huabs).mpr huabs1)
  have hrecip : Real.logb 2 (1 / |uIn|) ≤ 1 / ep :=
    (le_one_div hL hep).mpr heple
  have hlog : Real.logb 2 (1 / |uIn|) = -Real.logb 2 |uIn| := by
    rw [one_div, Real.logb_inv]
  have hp : (2 : ℝ) ^ (-(1 / ep)) ≤ |uIn| := by
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) huabs).mp
    linarith [hrecip]
  rw [abs_of_neg huIn] at hp
  exact ⟨by dsimp [Elem.uEps]; linarith, Elem.uEps_neg hep⟩

section Background
variable {n : ℕ} (hn : 4 ≤ n) {Λ kappa CE uIn V0 : ℝ}
    {O r phi Ominus rminus phiminus : ℝ × ℝ → ℝ}
    (hkappa : 0 < kappa) (hCE : 0 < CE)
    (hsmall : |uIn| ≤ min (1 / 2) ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n))))
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi ∧
      EqOn O Ominus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn phi phiminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        CE⁻¹ * |Real.log (-p.1)| ≤ |phi p| ∧ |phi p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) phi p| ∧
        |partialU (regionExt uIn V0) phi p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] phi) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) phi))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ O p ∧ O p ≤ CE * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) O p| ≤ CE * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (O q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (O q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph node COV-KAPPA (COVERING L.262): derive both H7 coefficient
bounds from the actual absolute-error row of the full B0-IN51 conclusion,
using precisely the corrected D6 background threshold. -/
theorem covBackground_radiusDerivative_of_inputs :
    ∀ p ∈ regionExt uIn V0,
      kappa / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V0) r p ∧
      partialV (regionExt uIn V0) r p ≤ kappa * |p.1| ^ (b0c n ^ 2 + 2) := by
  intro p hp
  have hu : p.1 < 0 := hp.2.1
  have hui : uIn < 0 := hp.1.trans_lt hu
  have habs : |p.1| ≤ |uIn| := by rw [abs_of_neg hu, abs_of_neg hui]; linarith [hp.1]
  have hbeta : 0 < 2 - b0alpha n := (b0Par_two_sub_alpha n hn).2.1
  have hratio : 0 ≤ kappa / (4 * CE) := by positivity
  have hpow := Real.rpow_le_rpow (abs_nonneg p.1)
    (habs.trans (hsmall.trans (min_le_right _ _))) hbeta.le
  have heq : ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n))) ^ (2 - b0alpha n) =
      kappa / (4 * CE) := by
    simpa only [one_div] using Real.rpow_inv_rpow hratio hbeta.ne'
  rw [heq] at hpow
  have hcoeff : CE * |p.1| ^ (2 - b0alpha n) ≤ kappa / 4 := by
    calc
      _ ≤ CE * (kappa / (4 * CE)) := mul_le_mul_of_nonneg_left hpow hCE.le
      _ = kappa / 4 := by field_simp
  have hH7 := (hB0IN51.2.2.2.2 p hp).2.2.2.2.2.2.2.2.1
  have hrad : 0 ≤ |p.1| ^ (b0c n ^ 2 + 2) := Real.rpow_nonneg (abs_nonneg p.1) _
  have herr : CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ≤
      kappa / 4 * |p.1| ^ (b0c n ^ 2 + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hrad]
  have hh := abs_le.mp hH7
  constructor <;> nlinarith [mul_nonneg hkappa.le hrad]

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph node COV-KAPPA (COVERING L.254–268; source L.2779 extension):
full model-level export from the verbatim B0-IN51 conclusion and the outgoing
coordinate equation. The H7 error and epsilon-endpoint domain obligation are
proved here rather than being strengthened predecessor assumptions. -/
theorem covKappa_fromBackground_of_inputs (outgoing : ℝ → ℝ → ℝ)
    (huIn : uIn < 0) (huIn1 : -1 < uIn)
    (hP2_renormalizedCoordinate : ∀ ep ∈ Ioc 0 (min 1 (Elem.eps1 uIn)), ∀ V ∈ Icc 0 V0,
      derivWithin (outgoing ep) (Icc 0 V0) V =
        (2 * |Elem.uEps ep| ^ (b0c n ^ 2) * partialV (regionExt uIn V0) r (Elem.uEps ep, V) /
          O (Elem.uEps ep, V)) ^ (ep * (2 - ep))) :
    ∀ ep ∈ Ioc 0 (min 1 (Elem.eps1 uIn)), ∀ V ∈ Icc 0 V0,
      min 1 (kappa / (2 * CE)) * (4 : ℝ) ^ (-(b0c n ^ 2 + 2)) ≤
        derivWithin (outgoing ep) (Icc 0 V0) V ∧
      derivWithin (outgoing ep) (Icc 0 V0) V ≤
        max 1 (2 * kappa * CE) * (2 : ℝ) ^ (-(b0c n ^ 2 + 2)) := by
  apply covKappa_of_inputs
    (fun ep V => O (Elem.uEps ep, V))
    (fun ep V => partialV (regionExt uIn V0) r (Elem.uEps ep, V)) outgoing
    hCE hkappa (min_le_left _ _)
  · intro ep hep V hV
    have hcone := covKappa_closedCone huIn huIn1 hep.1 (hep.2.trans (min_le_right _ _))
    have hp : (Elem.uEps ep, V) ∈ regionExt uIn V0 := ⟨hcone.1, hcone.2, hV⟩
    have hrows := hB0IN51.2.2.2.2 (Elem.uEps ep, V) hp
    rcases hrows with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hOl, hOu, _, _, _⟩
    have hrad := covBackground_radiusDerivative_of_inputs hn hkappa hCE hsmall hB0IN51 _ hp
    simpa only [Elem.abs_uEps, neg_div] using And.intro (And.intro hOl hOu) hrad
  · intro ep hep V hV
    simpa only [Elem.abs_uEps, neg_div] using hP2_renormalizedCoordinate ep hep V hV

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph nodes COV-CUT0, COV-CUTplus, COV-CUTm (COVERING L.224–228):
the consumed two-sided radial gap is derived directly from the full B0-IN51
source conclusion. Slice derivatives use the frozen within-domain partialV. -/
theorem covBackground_gap_of_inputs :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V0 → ∀ u ∈ Ico uIn 0,
      kappa / 4 * (b - a) * |u| ^ (b0c n ^ 2 + 2) ≤ r (u, b) - r (u, a) ∧
      r (u, b) - r (u, a) ≤ kappa * (b - a) * |u| ^ (b0c n ^ 2 + 2) := by
  intro a b ha hab hb u hu
  have hmaps : MapsTo (fun V : ℝ => (u, V)) (Icc a b) (regionExt uIn V0) :=
    fun V hV => ⟨hu.1, hu.2, ha.trans hV.1, hV.2.trans hb⟩
  have hr : ContDiffOn ℝ 4 r (regionExt uIn V0) := hB0IN51.1.2.2.2.1
  have hrd := hr.differentiableOn (by norm_num : (4 : WithTop ℕ∞) ≠ 0)
  have hcont : ContinuousOn (fun V : ℝ => r (u, V)) (Icc a b) :=
    hr.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
  have hd : ∀ V ∈ Ioo a b,
      HasDerivAt (fun V : ℝ => r (u, V)) (partialV (regionExt uIn V0) r (u, V)) V := by
    intro V hV
    exact (B0.hasDerivWithinAt_vslice (hrd _ (hmaps (Ioo_subset_Icc_self hV)))
      (hmaps.mono_left Ioo_subset_Icc_self)).hasDerivAt (isOpen_Ioo.mem_nhds hV)
  obtain ⟨V, hV, hslope⟩ := exists_deriv_eq_slope (fun V : ℝ => r (u, V)) hab hcont
    (fun V hV => (hd V hV).differentiableAt.differentiableWithinAt)
  rw [(hd V hV).deriv] at hslope
  have heq : r (u, b) - r (u, a) = partialV (regionExt uIn V0) r (u, V) * (b - a) := by
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
  have hbound := covBackground_radiusDerivative_of_inputs hn hkappa hCE hsmall hB0IN51
    (u, V) (hmaps (Ioo_subset_Icc_self hV))
  rw [heq]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hbound.1 (sub_pos.mpr hab).le]
  · nlinarith [mul_le_mul_of_nonneg_right hbound.2 (sub_pos.mpr hab).le]

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph node COV-CUTplus (COVERING L.242–248): discharge the radial-gap
predecessor from the original full B0-IN51 conclusion on the fixed background.
All remaining named branch inputs keep their source meanings. -/
theorem covCutplus_fromBackground_of_inputs {u Vflat : ℝ}
    {phiZero : ℝ → ℝ} (hu : u ∈ Ico uIn 0) 
    (hflat : 0 < Vflat) (hwidth : Vflat ≤ V0)
    (hB0_RPOS : |u| / 2 ≤ r (u, 0))
     :
    (0 < |u| / 2 ∧ |u| / 2 ≤ r (u, 0) ∧ r (u, 0) < r (u, Vflat) ∧
      (kappa / 4) * Vflat * |u| ^ ((b0c n)^2 + 2) ≤ r (u, Vflat) - r (u, 0)) ∧
    (r (u, 0) < r (u, Vflat) ∧ r (u, Vflat) ≤ r (u, V0)) ∧
    Function.support (fun x : ℝ => if x ∈ Icc 0 (r (u, Vflat)) then Chi.profile 5 (r (u, 0)) x else 0)
      ⊆ Icc (r (u, 0)) (r (u, Vflat)) ∧
    (∀ lam : ℝ, 0 ≤ lam → ∀ v ∈ Icc 0 (2 * r (u, Vflat)),
      (BpTheta2.coneData (r (u, Vflat)) (BpTheta2.family phiZero (r (u, 0)) lam)).radius v =
        (BpTheta2.coneData (r (u, Vflat)) phiZero).radius v) ∧
    (∀ lam : ℝ, 0 ≤ lam →
      (BpTheta2.coneData (r (u, Vflat)) (BpTheta2.family phiZero (r (u, 0)) lam)).radius '' Icc 0 (2 * r (u, Vflat)) =
        Icc 0 (r (u, Vflat))) := by
  have hgap : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V0 →
      kappa / 4 * (b - a) * |u| ^ (b0c n ^ 2 + 2) ≤ r (u, b) - r (u, a) ∧
      r (u, b) - r (u, a) ≤ kappa * (b - a) * |u| ^ (b0c n ^ 2 + 2) := by
    intro a b ha hab hb
    exact covBackground_gap_of_inputs hn hkappa hCE hsmall hB0IN51 a b ha hab hb u hu
  exact covCutplus_of_inputs hu.2 hkappa hflat hwidth hB0_RPOS hgap

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph node COV-CUT0 (COVERING L.232–238): discharge the radial-gap
predecessor from the original full B0-IN51 conclusion on the fixed background.
All remaining named branch inputs keep their source meanings. -/
theorem covCut0_fromBackground_of_inputs {u Vflat : ℝ}
    {phiZero : ℝ → ℝ} (D : ℝ → Set (ℝ × ℝ)) (Om rm psi : ℝ → ℝ × ℝ → ℝ)
    (hu : u ∈ Ico uIn 0)
    (hflat : 0 < Vflat) (hwidth : Vflat < V0)
    (hB0_RPOS : |u| / 2 ≤ r (u, 0))
    (hB0_DATA : ContDiffOn ℝ 3 phiZero (Icc 0 (r (u, V0))))
    (hB0_MAIN : ∀ W ∈ Ioc 0 V0,
      IsMaximalDevelopment 3 Λ (r (u, W)) phiZero (D W) (Om W) (rm W) (psi W) ∧
      (∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, W)) phiZero D' O' r' psi' →
          D' = D W ∧ EqOn O' (Om W) (D W) ∧ EqOn r' (rm W) (D W) ∧
          EqOn psi' (psi W) (D W)) ∧
      D W ≠ domainOfDependence (r (u, W)) ∧
      (∀ p ∈ D W, 0 < partialV (D W) (rm W) p) ∧
      Geom.IsFirstSingularPoint (r (u, W)) (D W) (2 * r (u, 0), 2 * r (u, 0)) ∧
      closure (D W) \ D W = {(2 * r (u, 0), 2 * r (u, 0))} ∪
        ({2 * r (u, 0)} ×ˢ Ioc (2 * r (u, 0)) (2 * r (u, W))) ∧
      singularBoundary (r (u, W)) (D W) = ∅) :
    Vflat ∈ Ioo (b0VGamma n u) V0 ∧
    r (u, Vflat) < r (u, V0) ∧
    (kappa / 4) * (V0 - Vflat) * |u| ^ ((b0c n)^2 + 2) ≤ r (u, V0) - r (u, Vflat) ∧
    ContDiffOn ℝ 3 phiZero (Icc 0 (r (u, Vflat))) ∧ ContDiffAt ℝ 3 phiZero (r (u, Vflat)) ∧
    (IsMaximalDevelopment 3 Λ (r (u, Vflat)) phiZero (D Vflat) (Om Vflat) (rm Vflat) (psi Vflat) ∧
      (∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (r (u, Vflat)) phiZero D' O' r' psi' →
          D' = D Vflat ∧ EqOn O' (Om Vflat) (D Vflat) ∧ EqOn r' (rm Vflat) (D Vflat) ∧
          EqOn psi' (psi Vflat) (D Vflat)) ∧
      D Vflat ≠ domainOfDependence (r (u, Vflat)) ∧
      (∀ p ∈ D Vflat, 0 < partialV (D Vflat) (rm Vflat) p) ∧
      Geom.IsFirstSingularPoint (r (u, Vflat)) (D Vflat) (2 * r (u, 0), 2 * r (u, 0)) ∧
      closure (D Vflat) \ D Vflat = {(2 * r (u, 0), 2 * r (u, 0))} ∪
        ({2 * r (u, 0)} ×ˢ Ioc (2 * r (u, 0)) (2 * r (u, Vflat))) ∧
      singularBoundary (r (u, Vflat)) (D Vflat) = ∅) ∧
    2 * r (u, 0) < 2 * r (u, Vflat) ∧
    (kappa / 2) * Vflat * |u| ^ ((b0c n)^2 + 2) ≤ 2 * r (u, Vflat) - 2 * r (u, 0) ∧
    (2 * r (u, 0), 2 * r (u, 0)) ≠ (2 * r (u, Vflat), 2 * r (u, Vflat)) ∧
    ({2 * r (u, 0)} ×ˢ Ioc (2 * r (u, 0)) (2 * r (u, Vflat))).Nonempty := by
  have hgap : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V0 →
      kappa / 4 * (b - a) * |u| ^ (b0c n ^ 2 + 2) ≤ r (u, b) - r (u, a) ∧
      r (u, b) - r (u, a) ≤ kappa * (b - a) * |u| ^ (b0c n ^ 2 + 2) := by
    intro a b ha hab hb
    exact covBackground_gap_of_inputs hn hkappa hCE hsmall hB0IN51 a b ha hab hb u hu
  have hgamma : b0VGamma n u ≤ 0 := (b0Vchart_neg (n := n) hu.2).le
  exact covCut0_of_inputs D Om rm psi hu.2 hkappa hgamma hflat hwidth hB0_RPOS hgap hB0_DATA hB0_MAIN

include hn hkappa hCE hsmall hB0IN51 in
/-- Graph node COV-CUTm (COVERING L.283–298): discharge the radial-gap
predecessor from the original full B0-IN51 conclusion on the fixed background.
All remaining named branch inputs keep their source meanings. -/
theorem covCutm_fromBackground_of_inputs {u uEps a Vsharp Vflat tildeV0 eta Cd Cc eps : ℝ}
    {D : Set (ℝ × ℝ)} {re scalar : ℝ → ℝ}
    (hu : u ∈ Ico uIn 0) (huEps : u ≤ uEps)  (hsharp : 0 < Vsharp)
    (hflat : Vflat = Vsharp / 2) (hwidth : Vsharp ≤ V0)
    (hsharpTilde : Vsharp ≤ tildeV0 / 2) (ha : a < Vsharp)
    (hrIn : 0 < r (u, Vflat)) (hCd : 0 < Cd) (hCc : 0 < Cc) (heps : 0 ≤ eps)
    (heps2 : eps ≤ kappa * Vsharp * |u| ^ (2 * eta) / (16 * Cd))
    (heps3 : eps ≤ kappa * Vflat * |u| ^ eta / (8 * Cc))
    (hBN05 : (Icc u uEps ×ˢ Icc 0 tildeV0) ⊆ D ∧
      ContDiffOn ℝ 4 re (Icc a Vsharp) ∧ ContDiffOn ℝ 3 scalar (Icc a Vsharp) ∧
      ∀ V ∈ Icc a Vsharp, 0 < derivWithin re (Icc a Vsharp) V)
    (hBN05_centre : re a = 0)
    (hBN05e : ∀ V ∈ Icc 0 Vsharp, |re V - r (u, V)| ≤ Cd * eps * |u| ^ ((b0c n)^2 + 2 - 2 * eta))
    (hRadiusC0 : |re 0 - r (u, 0)| ≤ Cc * eps * |u| ^ ((b0c n)^2 + 2 - eta)) :
    let mu := (kappa / 16) * Vsharp * |u| ^ ((b0c n)^2 + 2)
    (u, Vsharp) ∈ D ∧
    (∀ V ∈ Icc 0 Vsharp, |re V - r (u, V)| ≤ Cd * eps * |u| ^ ((b0c n)^2 + 2 - 2 * eta)) ∧
    0 < mu ∧ 2 * mu ≤ r (u, Vsharp) - r (u, Vflat) ∧
    r (u, Vflat) + mu ≤ re Vsharp ∧ 2 * mu ≤ r (u, V0) - r (u, Vflat) ∧
    2 * re 0 < 2 * r (u, Vflat) ∧
    ContDiffOn ℝ 4 re (Icc a Vsharp) ∧ StrictMonoOn re (Icc a Vsharp) ∧
    BijOn re (Icc a Vsharp) (Icc 0 (re Vsharp)) ∧
    Icc 0 (r (u, Vflat) + mu) ⊆ Icc 0 (re Vsharp) ∧
    ContDiffOn ℝ 4 (Function.invFunOn re (Icc a Vsharp)) (Icc 0 (re Vsharp)) ∧
    ContDiffOn ℝ 3 (fun rho => scalar (Function.invFunOn re (Icc a Vsharp) rho)) (Icc 0 (r (u, Vflat))) ∧
    r (u, Vflat) ∈ interior (Icc 0 (re Vsharp)) := by
  have hgap : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ V0 →
      kappa / 4 * (b - a) * |u| ^ (b0c n ^ 2 + 2) ≤ r (u, b) - r (u, a) ∧
      r (u, b) - r (u, a) ≤ kappa * (b - a) * |u| ^ (b0c n ^ 2 + 2) := by
    intro a b ha hab hb
    exact covBackground_gap_of_inputs hn hkappa hCE hsmall hB0IN51 a b ha hab hb u hu
  exact covCutm_of_inputs hu.2 huEps hkappa hsharp hflat hwidth hsharpTilde ha hrIn hCd hCc heps heps2 heps3 hgap hBN05 hBN05_centre hBN05e hRadiusC0

end Background
end CriticalCollapse.CovRootB
