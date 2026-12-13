module

public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.MiscBGB.JacobianChart
public import CriticalCollapse.Proofs.MiscBGB.SlopeUniform
public import CriticalCollapse.Proofs.MiscBGB.SharpWidth

@[expose] public section

namespace CriticalCollapse.MiscBGB
open Set Gt36

/-- Graph node S2-SLOPE-E, with the sharper S2-K20 epsilon-half conclusion
(BDFAM-CLOSE sections 2.1, 2.2 and 2.6). The complete source S2-C0 (with the exact result of s2C0_of_source_charts)
conclusion, including its scalar clause, and the complete RR-65-4 and
BD-V conclusions are retained as named predecessors. The source
integral defines the outgoing chart and its inverse. Full tilde-V
comparability supplies inverse endpoints/range internally. No seam,
transfer, pullback, endpoint-identification or inverse-range premise
is present. The U^-12, K=20 and K=100 bounds share one constant before the family index. -/
theorem s2SlopeE_of_graph_predecessors {J : Type*} {n : ℕ} (hn : 4 ≤ n)
    {De : J → Set (ℝ × ℝ)} {Omega2e re phie : J → ℝ × ℝ → ℝ}
    {uIn V eps : J → ℝ} {gammaTrace : J → ℝ → ℝ} {c Lambda KV kappa A At : ℝ}
    (hcn : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    let chi : J → ℝ → ℝ := fun j => stripOutgoingCoordinate (Elem.uEps (eps j)) c (eps j) (gammaTrace j)
    let Ve : J → ℝ := fun j => chi j (V j)
    let inverseChart : J → ℝ → ℝ := fun j => Function.invFunOn (chi j) (Icc (V j) 0)
    ∀ (hA : 1 ≤ A) (hAt : 1 ≤ At) (hKV : 0 ≤ KV) (hkappa : 0 ≤ kappa)
      (hu : ∀ j, uIn j ≤ Elem.uEps (eps j) ∧ Elem.uEps (eps j) < 0)
      (hV : ∀ j, V j ≤ 0)
      (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (De j) (Omega2e j) (re j) (phie j))
      (hi : ∀ j, De j ⊆ closure (interior (De j)))
      (hDomain : ∀ j, Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0 ⊆ De j)
      (hTildeVComparability : ∀ j t, t ∈ Icc (V j) 0 →
        HasDerivWithinAt (chi j)
          ((2 * |Elem.uEps (eps j)| ^ (c ^ 2) / gammaTrace j t) ^ (eps j * (2 - eps j)))
          (Icc (V j) 0) t ∧
        At⁻¹ * (4 : ℝ) ^ (-(c ^ 2 + 2)) ≤
          (2 * |Elem.uEps (eps j)| ^ (c ^ 2) / gammaTrace j t) ^ (eps j * (2 - eps j)) ∧
        (2 * |Elem.uEps (eps j)| ^ (c ^ 2) / gammaTrace j t) ^ (eps j * (2 - eps j)) ≤ 4 * At)
      (hS2C0 : ∃ uR Cr Cru Cg Cn epsR : ℝ,
        0 < uR ∧ 0 < Cr ∧ 0 < Cru ∧ 0 < Cg ∧ 0 < Cn ∧ 0 < epsR ∧ ∀ j,
        |uIn j| ≤ uR → eps j ≤ epsR →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
          |partialU (De j) (re j) p| ≤ Cru ∧
          |bondiGammabar (De j) (re j) p| ≤ Cg ∧
          |partialU (De j) (phie j) p| ≤ Cn * |p.1| ^ (-1 : ℝ))
      (hBDV : ∀ j,
        |V j| ≤ KV * |Elem.uEps (eps j)| ^ (1 / (n : ℝ)) ∧
        |V j| ^ n ≤ 2 * KV ^ n * |Elem.uEps (eps j)| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2) ∧
        |V j| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |Elem.uEps (eps j)| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) ∧
        |Ve j| ≤ kappa * |V j|)
      (hRR654 : ∀ j, ContDiffOn ℝ 3 (phie j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Omega2e j) q)) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 4 (re j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧ ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (De j) (re j) p ∧
      partialV (De j) (re j) p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      A⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma (De j) (Omega2e j) (re j) p ∧
      bondiGamma (De j) (Omega2e j) (re j) p ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      A⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ (Omega2e j) p ∧
      (Omega2e j) p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV (De j) (phie j) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (fun q => Real.log ((Omega2e j) q)) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (re j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV (De j) (partialV (De j) (phie j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (partialV (De j) (fun q => Real.log ((Omega2e j) q))) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (re j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |(inverseChart j) p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (phie j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |(inverseChart j) p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1))) ,
      ∃ U C E : ℝ, 0 < U ∧ 0 < C ∧ 0 < E ∧ ∀ j,
        |uIn j| ≤ U → 0 < eps j → eps j ≤ E →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          (∀ q : KFamily,
            |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| ≤ C * |p.1| ^ (-12 : ℝ) ∧
            |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| ≤ C * |p.1| ^ (-20 : ℝ) ∧
            |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| ≤ C * |p.1| ^ (-100 : ℝ)) ∧
          |partialV (De j) (KFamily.value .radialNull (De j) (Omega2e j) (re j) (phie j)) p| ≤
            C * |p.1| ^ (-8 : ℝ) := by
  intro chi Ve inverseChart hA hAt hKV hkappa hu hV hsol hi hDomain hTildeVComparability hS2C0 hBDV hRR654
  have hAt0 : 0 < At := lt_of_lt_of_le (by norm_num) hAt
  have hk1 : 0 < At⁻¹ * (4 : ℝ) ^ (-(c ^ 2 + 2)) := by positivity
  have hTilde := hTildeVComparability
  have hChart := fun j => stripOutgoingCoordinate_inverse_of_jacobian (c := c) (eps := eps j)
    (gamma := gammaTrace j) (hV j) hk1
    (fun t ht => ⟨(hTilde j t ht).1, (hTilde j t ht).2.1⟩)
  obtain ⟨uR, Cr, Cru, Cg, Cn, eR, huR, hCr, hCru, hCg, hCn, heR, hC0⟩ := hS2C0
  let U := min 1 uR
  have hU : 0 < U := lt_min (by norm_num) huR
  let Jgood := {j : J // |uIn j| ≤ U ∧ 0 < eps j ∧ eps j ≤ eR}
  let B := 1 + 2 * KV + 2 * kappa * KV
  have hB : 1 ≤ B := by dsimp [B]; nlinarith only [hKV, mul_nonneg hkappa hKV]
  have hKV2B : 2 * KV ≤ B := by dsimp [B]; nlinarith only [hKV, mul_nonneg hkappa hKV]
  have hK2B : 2 * kappa * KV ≤ B := by dsimp [B]; nlinarith only [hKV, mul_nonneg hkappa hKV]
  have hUall : ∀ (j : Jgood) p, p ∈ Icc (uIn j.1) (Elem.uEps (eps j.1)) ×ˢ Icc (Ve j.1) 0 →
      0 < |p.1| ∧ |p.1| ≤ 1 := by
    intro j p hp
    have hneg : p.1 < 0 := hp.1.2.trans_lt (hu j.1).2
    have hinneg : uIn j.1 < 0 := (hu j.1).1.trans_lt (hu j.1).2
    refine ⟨abs_pos.mpr hneg.ne, ?_⟩
    have hab : |p.1| ≤ |uIn j.1| := by
      rw [abs_of_neg hneg, abs_of_neg hinneg]
      linarith only [hp.1.1]
    exact hab.trans (j.2.1.trans (min_le_left _ _))
  have hWidth : ∀ (j : Jgood) p, p ∈ Icc (uIn j.1) (Elem.uEps (eps j.1)) ×ˢ Icc (Ve j.1) 0 →
      |p.2| ≤ B * |p.1| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / (2 * (n : ℝ))) ∧
      |inverseChart j.1 p.2| ≤ B * |p.1| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / (2 * (n : ℝ))) := by
    intro j p hp
    have hTU : |Elem.uEps (eps j.1)| ≤ |p.1| := by
      rw [abs_of_neg (hu j.1).2, abs_of_neg (hp.1.2.trans_lt (hu j.1).2)]
      linarith only [hp.1.2]
    have hVbound := sharp_width_from_power hn (abs_nonneg _) (hUall j p hp).1 hTU hKV
      (hBDV j.1).2.1
    have hwabs : |p.2| ≤ |Ve j.1| := by
      rw [abs_of_nonpos hp.2.2, abs_of_nonpos (hChart j.1).1]
      linarith only [hp.2.1]
    have hI := ((hChart j.1).2.2.2 p.2 hp.2).1
    have hiabs : |inverseChart j.1 p.2| ≤ |V j.1| := by
      rw [abs_of_nonpos hI.2, abs_of_nonpos (hV j.1)]
      linarith only [hI.1]
    constructor
    · calc
        _ ≤ |Ve j.1| := hwabs
        _ ≤ kappa * |V j.1| := (hBDV j.1).2.2.2
        _ ≤ kappa * (2 * KV * |p.1| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / (2 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hVbound hkappa
        _ = (2 * kappa * KV) * |p.1| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / (2 * (n : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hK2B (by positivity)
    · exact hiabs.trans (hVbound.trans (mul_le_mul_of_nonneg_right hKV2B (by positivity)))
  have hCgood := fun (j : Jgood) => hC0 j.1 (j.2.1.trans (min_le_right _ _)) j.2.2.2
  obtain ⟨C, hC, hSlopes⟩ := slope_uniform_core (J := Jgood) hn
    (De := fun j => De j.1) (Omega2e := fun j => Omega2e j.1)
    (re := fun j => re j.1) (phie := fun j => phie j.1)
    (uIn := fun j => uIn j.1) (uEnd := fun j => Elem.uEps (eps j.1))
    (Ve := fun j => Ve j.1) (inverseChart := fun j => inverseChart j.1)
    hA hB hCr hCru hCn (fun j => hsol j.1) (fun j => hi j.1)
    (fun j => hDomain j.1) hUall hWidth
    (fun j p hp => ⟨(hCgood j p hp).1, (hCgood j p hp).2.1,
      (hCgood j p hp).2.2.1, (hCgood j p hp).2.2.2.1⟩)
    (fun j p hp => (hCgood j p hp).2.2.2.2) (fun j => hRR654 j.1)
  refine ⟨U, C, eR, hU, hC, heR, ?_⟩
  intro j hj he hcut p hp
  let jg : Jgood := ⟨j, hj, he, hcut⟩
  have hs := hSlopes jg p hp
  have hUp := hUall jg p hp
  refine ⟨fun q => ⟨hs.1 q, (hs.1 q).trans ?_, (hs.1 q).trans ?_⟩, hs.2⟩
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hUp.1 hUp.2 (by norm_num : (-20 : ℝ) ≤ -12)) hC.le
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hUp.1 hUp.2 (by norm_num : (-100 : ℝ) ≤ -12)) hC.le

end CriticalCollapse.MiscBGB
