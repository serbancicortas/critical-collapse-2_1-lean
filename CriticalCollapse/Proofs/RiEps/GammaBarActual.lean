module

public import CriticalCollapse.Proofs.RiEps.RadiusMixedFourth
public import CriticalCollapse.Proofs.RiEps.Bondi

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-BCU ( §4): the actual
one-n gammabar representative and its first two outgoing jets.
Every interchange uses only the frozen C4 radius regularity. -/
theorem gammaBar_oneN_jets
    {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hclosure : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 4 r D) {p : ℝ × ℝ} (hp : p ∈ D) :
    let gb := fun q => -2*partialU D r q
    partialU D gb p = -2*partialU D (partialU D r) p ∧
    partialV D (partialU D gb) p = -2*partialU D (partialU D (partialV D r)) p ∧
    partialV D (partialV D (partialU D gb)) p =
      -2*partialU D (partialU D (partialV D (partialV D r))) p := by
  intro gb
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have hrU3 : ContDiffOn ℝ 3 (partialU D r) D := contDiffOn_partialU hr hD
  have hrUU2 : ContDiffOn ℝ 2 (partialU D (partialU D r)) D := contDiffOn_partialU hrU3 hD
  have hrV3 : ContDiffOn ℝ 3 (partialV D r) D := contDiffOn_partialV hr hD
  have hrUV2 : ContDiffOn ℝ 2 (partialU D (partialV D r)) D := contDiffOn_partialU hrV3 hD
  have he : EqOn (partialU D gb) (fun q => -2*partialU D (partialU D r) q) D := by
    intro q hq
    exact GT03.partialU_const_mul (-2) (hD q hq) ((hrU3.differentiableOn (by norm_num)) q hq)
  have hswap : EqOn (partialV D (partialU D (partialU D r)))
      (partialU D (partialU D (partialV D r))) D := by
    intro q hq
    have h0 : EqOn (partialV D (partialU D r)) (partialU D (partialV D r)) D :=
      fun z hz => (partialU_partialV_comm hr2 hD hz (hclosure hz)).symm
    exact (partialU_partialV_comm (hrU3.of_le (by norm_num)) hD hq (hclosure hq)).symm.trans
      (partialU_congr h0 hq)
  have hev : EqOn (partialV D (partialU D gb))
      (fun q => -2*partialU D (partialU D (partialV D r)) q) D := by
    intro q hq
    rw [partialV_congr he hq,GT03.partialV_const_mul (-2) (hD q hq)
      ((hrUU2.differentiableOn (by norm_num)) q hq),hswap hq]
  have hswap2 : EqOn (partialV D (partialU D (partialV D r)))
      (partialU D (partialV D (partialV D r))) D :=
    fun q hq => (partialU_partialV_comm (hrV3.of_le (by norm_num)) hD hq (hclosure hq)).symm
  refine ⟨he hp,hev hp,?_⟩
  rw [partialV_congr hev hp,GT03.partialV_const_mul (-2) (hD p hp)
    (differentiableWithinAt_partialU hrUV2 hD hp),
    ← partialU_partialV_comm hrUV2 hD hp (hclosure hp),partialU_congr hswap2 hp]

/-- Graph node RIE-BCU ( §4): all three
missing one-n gammabar bounds hold for the actual radius representative.
The radial expressions are precisely the first two BCL conversions.
C(B) is uniform before the solution and all geometric scales. -/
theorem gammaBar_oneN_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → D ⊆ closure (interior D) → ContDiffOn ℝ 4 r D →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U V A : ℝ}, 0 ≤ U → 0 < V → 0 ≤ A →
      1/4 ≤ partialV D r p →
      |partialV D (partialV D r) p| ≤ B/V →
      |partialU D (partialU D r) p| ≤ B*U →
      |partialU D (partialU D (partialV D r)) p| ≤ B*A →
      |partialU D (partialU D (partialV D (partialV D r))) p| ≤ B*A/V →
      let gb := fun q => -2*partialU D r q
      let P := partialV D r p
      |partialU D gb p| ≤ C*U ∧
      |partialV D (partialU D gb) p/P| ≤ C*A ∧
      |partialV D (partialV D (partialU D gb)) p/P^2-
        partialV D (partialV D r) p*partialV D (partialU D gb) p/P^3| ≤ C*A/V := by
  let C := 1+32*B+128*B^2
  have hC2 : 2*B ≤ C := by dsimp only [C]; nlinarith only [hB,sq_nonneg B]
  have hC8 : 8*B ≤ C := by dsimp only [C]; nlinarith only [hB,sq_nonneg B]
  have hC32 : 32*B+128*B^2 ≤ C := by dsimp only [C]; linarith only []
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D r hD hclosure hr p hp U V A hU hV hA hP hh hruu hruuv hruuvv gb P
  have H := gammaBar_oneN_jets hD hclosure hr hp
  change partialU D gb p = _ ∧ partialV D (partialU D gb) p = _ ∧
    partialV D (partialV D (partialU D gb)) p = _ at H
  have hfirst : |partialU D gb p| ≤ 2*B*U := by
    rw [H.1,abs_mul]
    norm_num
    linarith only [hruu]
  have HBCL := bcl_algebra (a := partialV D (partialU D gb) p)
    (b := partialV D (partialV D (partialU D gb)) p) (d := 0) (j := 0)
    (h := partialV D (partialV D r) p) hP
  have hv1 : |partialV D (partialU D gb) p| ≤ 2*B*A := by
    rw [H.2.1,abs_mul]
    norm_num
    linarith only [hruuv]
  have hv2 : |partialV D (partialV D (partialU D gb)) p| ≤ 2*B*A/V := by
    rw [H.2.2,abs_mul]
    norm_num
    simp only [div_eq_mul_inv] at hruuvv ⊢
    nlinarith only [hruuvv]
  refine ⟨hfirst.trans (by gcongr),?_,?_⟩
  · calc
      _ ≤ 4*|partialV D (partialU D gb) p| := HBCL.1
      _ ≤ 4*(2*B*A) := by gcongr
      _ ≤ C*A := by nlinarith only [mul_le_mul_of_nonneg_right hC8 hA]
  · calc
      _ ≤ 16*|partialV D (partialV D (partialU D gb)) p|+
          64*|partialV D (partialV D r) p| *|partialV D (partialU D gb) p| := HBCL.2.1
      _ ≤ 16*(2*B*A/V)+64*(B/V)*(2*B*A) := by gcongr
      _ = (32*B+128*B^2)*A/V := by ring
      _ ≤ C*A/V := by gcongr

end CriticalCollapse.RiEps
