module

public import CriticalCollapse.Proofs.Ria279.C2CrudeLapse
public import CriticalCollapse.Proofs.Rij276.RadiusIntegrals
public import CriticalCollapse.Proofs.Rie278.Jets

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211 Riabc272 Rij276

/-- Graph node C2PHI-L, E4(iii) (C2PHI-I L292–298): the
second outgoing radius derivative has its linear radius weight.
The third mixed derivative is obtained from the radius wave equation;
the centre jet is the landed C2PHI-JET conclusion. -/
theorem c2phiL_radius_source {Λ c K C uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    let CG := 7*C+8*|Λ| *C^2
    let A := 4*CG+16*C
    let B := 4*CG+2*A
    let T := 1+32*C+4*A+A+B+(4*C+(3/2)*A)
    let L := (4/3)*T+4*T+4*T^2+2*|Λ| *C
    let J := (|Λ|/2)*(C*(1+L)+3*C/4)
    let D := regionK (c^2) K uIn
    ∀ p ∈ D,
      |partialU D (partialV D (partialV D r)) p| ≤ J*(|p.1|/|p.2|)^(c^2+1) ∧
      |partialV D (partialV D r) p| ≤ 4*J*r p*(|p.1|/|p.2|)^(c^2+1) := by
  intro CG A B T L J D
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hT : 0 ≤ T := by dsimp [T,B,A,CG]; positivity
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have H := c2phiL_lapse_source hΛ hc hc1 hK hC huIn hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have E := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hcl (q : ℝ × ℝ) (hqD : q ∈ D) : q ∈ closure (interior D) := by
    obtain ⟨a,b,hab,hqT,htri⟩ := riaBc_region_triangle_cover (sq_nonneg c) hK huIn hP1 q hqD
    exact (closure_mono (interior_mono htri)) (mem_closure_interior_centreTriangle hab hqT)
  have hder := radiusWave_derivatives hs hcl
  have hjets := Rie278.c2phiJet hK huIn hP1 (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1
    (fun q hqD => (hs.2.2.2.2.2.2 q hqD).1)
    (fun q hqD => (hs.2.2.2.2.2.2 q hqD).2.1)
    (fun t ht => by
      obtain ⟨b,h,htb,_hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1 ht
      have htD : (t,t) ∈ D := by simpa using htube t ⟨le_rfl,htb.le⟩ 0 ⟨le_rfl,hh.le⟩
      exact ⟨(hΓ t htD).1,(hΓ t htD).2.1,(hΓ t htD).2.2.2.2⟩)
  have hpoint (q : ℝ × ℝ) (hqD : q ∈ D) :
      |partialU D (partialV D (partialV D r)) q| ≤ J*(|q.1|/|q.2|)^(c^2+1) := by
    have hv : q.2 < 0 := (hD0 hqD).2
    have hU : 0 < |q.1| := abs_pos.mpr hqD.2.1.ne
    have hV : 0 < |q.2| := abs_pos.mpr hv.ne
    have hX : 0 < |q.1|/|q.2| := div_pos hU hV
    have hX1 : 1 ≤ |q.1|/|q.2| := (one_le_div hV).2 (by
      rw [abs_of_neg hqD.2.1,abs_of_neg hv]; linarith only [hqD.2.2.1])
    have hXmono := Real.rpow_le_rpow_of_exponent_le hX1 (show c^2 ≤ c^2+1 by linarith)
    have hg := (E q hqD).1
    have hr0 := (hdata.1 q hqD).1
    have hRU : r q ≤ |q.1| := by rw [abs_of_neg hqD.2.1]; linarith only [hg.2.2.2.2.2.1,hv,hqD.2.1]
    have hrv : |partialV D r q| ≤ 3/4 := abs_le.mpr ⟨by linarith only [hg.1],hg.2.1⟩
    have hO := (hs.2.2.2.2.2.1 q hqD).le
    have hVb := (H q hqD).2
    change |partialV D Ω q| ≤ C*(1+L)*|q.1|^(c^2)*|q.2|^(-c^2-1) at hVb
    have he : |q.1|^(c^2)*|q.2|^(-c^2-1) = (|q.1|/|q.2|)^(c^2)/|q.2| := by
      rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (|q.1|^(c^2)) (|q.2|^(c^2)),
        ← Real.rpow_neg hV.le,div_eq_mul_inv _ |q.2|,← Real.rpow_neg_one |q.2|,mul_assoc,← Real.rpow_add hV]
      congr 1
    have heX : (|q.1|/|q.2|)^(c^2)*(|q.1|/|q.2|) = (|q.1|/|q.2|)^(c^2+1) :=
      (Real.rpow_add_one hX.ne' (c^2)).symm
    have h1 : |r q*partialV D Ω q| ≤ C*(1+L)*(|q.1|/|q.2|)^(c^2+1) := by
      rw [abs_mul,abs_of_nonneg hr0]
      calc
        _ ≤ |q.1| *(C*(1+L)*|q.1|^(c^2)*|q.2|^(-c^2-1)) :=
          mul_le_mul hRU hVb (abs_nonneg _) hU.le
        _ = C*(1+L)*((|q.1|/|q.2|)^(c^2)*(|q.1|/|q.2|)) := by
          rw [show |q.1| *(C*(1+L)*|q.1|^(c^2)*|q.2|^(-c^2-1)) =
            C*(1+L)*|q.1| *(|q.1|^(c^2)*|q.2|^(-c^2-1)) by ring,he]; ring
        _ = _ := by rw [heX]
    have h2 : |Ω q*partialV D r q| ≤ (3*C/4)*(|q.1|/|q.2|)^(c^2+1) := by
      rw [abs_mul,abs_of_nonneg hO]
      have hh := mul_le_mul (hΩ q hqD) hrv (abs_nonneg _) (by positivity : 0 ≤ C*(|q.1|/|q.2|)^(c^2))
      have hm := mul_le_mul_of_nonneg_left hXmono (show 0 ≤ 3*C/4 by positivity)
      nlinarith only [hh,hm]
    rw [(hder q hqD).1,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := (abs_add_le _ _).trans (add_le_add h1 h2)
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ |Λ|/2 by positivity)
    dsimp only [J]
    nlinarith only [hm]
  intro p hpD
  refine ⟨hpoint p hpD,?_⟩
  have huv : p.1 ≤ p.2 := hpD.2.2.1
  have hv : p.2 < 0 := (hD0 hpD).2
  have htri := riaEs_region_triangle (sq_nonneg c) hK hpD
  have hseg (s : ℝ) (ht : s ∈ Icc p.1 p.2) : (s,p.2) ∈ D := htri ⟨ht.1,ht.2,le_rfl⟩
  have hrv2 := contDiffOn_partialV (n := 2) hs.2.2.2.1 hs.2.1
  have hrvv1 := contDiffOn_partialV (n := 1) hrv2 hs.2.1
  have hh := incoming_null_majorant (B := fun _ => J*(|p.1|/|p.2|)^(c^2+1)) huv (hrvv1.continuousOn.comp (by fun_prop) hseg) hseg
    (fun s ht => hrvv1.differentiableOn (by norm_num) _ (hseg s ⟨ht.1.le,ht.2.le⟩))
    (fun s ht => (hpoint _ (hseg s ⟨ht.1.le,ht.2.le⟩)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (show |s| ≤ |p.1| by
          rw [abs_of_neg (ht.2.trans hv),abs_of_neg hpD.2.1]; linarith only [ht.1])
          (abs_nonneg p.2)) (by positivity : 0 ≤ c^2+1)) hJ)) intervalIntegrable_const
  rw [(hjets p.2 ⟨hpD.1.trans huv,hv⟩).2.1,sub_zero,intervalIntegral.integral_const] at hh
  simp only [smul_eq_mul] at hh
  have hgap : p.2-p.1 ≤ 4*r p := by linarith only [(E p hpD).1.2.2.2.2.1]
  have hm := mul_le_mul_of_nonneg_right hgap (show 0 ≤ J*(|p.1|/|p.2|)^(c^2+1) by positivity)
  nlinarith only [hh,hm]

end CriticalCollapse.Ria279
