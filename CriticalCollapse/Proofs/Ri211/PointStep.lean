module

public import CriticalCollapse.Proofs.Ri211.ForcingIntegral
public import CriticalCollapse.Proofs.Ri211.SourceForcing
public import CriticalCollapse.Proofs.Ri211.EnergyCubic

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/-- Graph node RIA-ES: the complete Step 2
majorant on one compact centre triangle. The sole flux input is exactly the
actual-supremum conclusion of riaEs_supremum_control, with its radius weight
retained at every point; it is discharged in the final root. -/
theorem riaEs_point_step {G : Set (ℝ × ℝ)} {Λ c K uIn C u v M : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (huIn : uIn < 0) (huIn1 : |uIn| ≤ 1) (hC : 1 ≤ C) (hM : 0 ≤ M)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ G, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (huv : u < v) (hroot : (u,v) ∈ G) :
    let δ := (1-c^2)*(3+2*c^2)/2
    let f := fun q => φ q-phi c q
    let W := r (u,v)*|u|^(2*δ)
    let L := Real.sqrt (max 0 (Real.log (1/K)))+Real.sqrt (16/(7*Real.exp 1))
    (∀ q ∈ centreTriangle u v, energy G f q ≤ M*(r q*|q.1|^(2*δ))) →
    energy G f (u,v) ≤ ((3/8)*M+C*(20*K^(1/2-c^2)+8*L)*Real.sqrt M)*W := by
  intro δ f W L hE
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hR := hregion hroot
  have hu : u < 0 := hR.2.1
  have hv : v < 0 := hR.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)))
  have hT := hpast (u,v) hroot
  have hD0 : G ⊆ D0 := by
    intro q hqG
    have hh := hregion hqG
    exact ⟨hh.2.2.1,hh.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hh.2.1.ne) _)))⟩
  have hrt : (u,v) ∈ centreTriangle u v := ⟨le_rfl,huv.le,le_rfl⟩
  have hz := riaIe_source_centre huv hs hdata hD0 hT
  have hf : ContDiffOn ℝ 2 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hr2 : ContDiffOn ℝ 2 r G := hs.2.2.2.1.of_le (by norm_num)
  have hpos : ∀ q ∈ centreTriangle u v, q.1 < q.2 → 0 < r q := by
    intro q hqT hlt
    have hh := hdata.1 q (hT hqT)
    exact lt_of_le_of_ne hh.1 (fun he => hlt.ne (hh.2.mp he.symm))
  have hmon := improveA3_radius_monotonicity hs hΛ.le huv hT
    (fun q hqT => (hdata.1 q (hT hqT)).1)
    (fun t ht => ⟨(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2.1⟩)
  have hδ : 0 < δ := (riaEs_exponent_margins hc hc1).1
  have hr0 : 0 ≤ r (u,v) := (hdata.1 _ hroot).1
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hWeight : ∀ q ∈ centreTriangle u v, r q*|q.1|^(2*δ) ≤ W := by
    intro q hqT
    have hq0 : q.1 < 0 := (hqT.2.1.trans hqT.2.2).trans_lt hv
    have habs : |q.1| ≤ |u| := by rw [abs_of_neg hq0,abs_of_neg hu]; linarith only [hqT.1]
    exact mul_le_mul (hmon.2.1 q hqT) (Real.rpow_le_rpow (abs_nonneg _) habs (by positivity))
      (Real.rpow_nonneg (abs_nonneg _) _) hr0
  have hEB : ∀ q ∈ centreTriangle u v, energy G f q ≤ M*W :=
    fun q hqT => (hE q hqT).trans (mul_le_mul_of_nonneg_left (hWeight q hqT) hM)
  have ha : ContinuousOn (partialU G f) (centreTriangle u v) :=
    (contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn.mono hT
  have hb : ContinuousOn (partialV G f) (centreTriangle u v) :=
    (contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn.mono hT
  have hfa : ∀ t ∈ Icc u v, (∫ s in u..t, (partialU G f (s,t))^2) ≤ M*W := by
    intro t ht
    have he := hEB (u,t) ⟨le_rfl,ht.1,ht.2⟩
    have hn : 0 ≤ ∫ x in u..t, (partialV G f (u,x))^2 :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
    dsimp only [energy] at he
    linarith only [he,hn]
  have hfb : ∀ s ∈ Icc u v, (∫ t in s..v, (partialV G f (s,t))^2) ≤ M*W := by
    intro s hs'
    have he := hEB (s,v) ⟨hs'.1,hs'.2,le_rfl⟩
    have hn : 0 ≤ ∫ x in s..v, (partialU G f (x,v))^2 :=
      intervalIntegral.integral_nonneg hs'.2 (fun _ _ => sq_nonneg _)
    dsimp only [energy] at he
    linarith only [he,hn]
  have hGeom := riaEs_source_geometry hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr (u,v) hroot
  have hgap : v-u ≤ 4*r (u,v) := by linarith only [hGeom.2.2.2.2.1]
  have hrU : r (u,v) ≤ |u| := by rw [abs_of_neg hu]; linarith only [hGeom.2.2.2.2.2,hu,hv]
  have hU1 : |u| ≤ 1 := (show |u| ≤ |uIn| by
    rw [abs_of_neg hu,abs_of_neg huIn]; linarith only [hR.1]).trans huIn1
  have hboundary : K*|u|^(c^2+2) ≤ |v| := by rw [abs_of_neg hv]; linarith only [hR.2.2.2]
  have hcont := riaIe_errors_continuous c hs.2.1 hD0 hr2 hf hT hz hpos
  have hForcing := riaEs_source_forcing hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
  have hmajor : ∀ q ∈ centreTriangle u v,
      |riaErrorII G r f c q| ≤
        4*C*r (u,v)*(|q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)*|partialU G f q|)+
        2*C*r (u,v)*(|q.1|^(c^2-1)*|q.2|^(-c^2)*|partialV G f q|)+
        2*C*(Real.sqrt (|q.1|/|q.2|)*|partialV G f q|) := by
    intro q hqT
    by_cases he : q.1 = q.2
    · have hqe : q = (q.1,q.1) := Prod.ext rfl he.symm
      have hU0 : partialU G f q = 0 := by rw [hqe]; exact (hz q.1 ⟨hqT.1,hqT.2.1.trans hqT.2.2⟩).2.2.2.1
      have hV0 : partialV G f q = 0 := by rw [hqe]; exact (hz q.1 ⟨hqT.1,hqT.2.1.trans hqT.2.2⟩).2.2.2.2
      simp [riaErrorII,GarfR.energyErrorII,hU0,hV0]
    · have hq0 := hD0 (hT hqT)
      have hUq : 0 < |q.1| := abs_pos.mpr (hq0.1.trans_lt hq0.2).ne
      have hVq : 0 < |q.2| := abs_pos.mpr hq0.2.ne
      have hk := riaEs_kernel_algebra (d := c^2) hUq hVq
      have hh := (hForcing q (hT hqT) (lt_of_le_of_ne hqT.2.1 he)).2
      rw [abs_mul] at hh
      have hk₁ : r q*(|q.1|/|q.2|)^(c^2)*(|q.1| *|q.2|)^(-(1:ℝ)/2) =
          r q*(|q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)) := by rw [mul_assoc,hk.1]
      have hk₂ : r q*(|q.1|/|q.2|)^(c^2)/|q.1| = r q*(|q.1|^(c^2-1)*|q.2|^(-c^2)) := by
        rw [mul_div_assoc,hk.2.1]
      rw [hk₁,hk₂,hk.2.2] at hh
      have hm₁ := mul_le_mul_of_nonneg_right (hmon.2.1 q hqT)
        (show 0 ≤ 4*C*(|q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2))*|partialU G f q| by positivity)
      have hm₂ := mul_le_mul_of_nonneg_right (hmon.2.1 q hqT)
        (show 0 ≤ 2*C*(|q.1|^(c^2-1)*|q.2|^(-c^2))*|partialV G f q| by positivity)
      nlinarith only [hh,hm₁,hm₂]
  have hII := riaEs_forcing_integral huv.le hv hK hr0 hrU hM hC0 hc hc1 hU1 hgap hboundary
    ha hb hcont.2 hfa hfb hmajor
  have hlocal := riaEs_region_small (sq_nonneg c) hc1 hK hC0 huIn hsmall hR
  have hI := riaEs_cubic_integral huv hv hΛ.le hC0 (sq_nonneg c) (mul_nonneg hM hW) hlocal hs hdata hD0 hT
    (fun q hqT => hp q (hT hqT)) (fun q hqT => hq q (hT hqT)) (fun q hqT => hrr q (hT hqT)) hEB
  have hIE := (riaIe_root huv.le hs hdata hD0 hT).1
  change energy G f (u,v) ≤ (∫ s in u..v, ∫ t in s..v, (|riaErrorI G r f (s,t)|+|riaErrorII G r f c (s,t)|)) at hIE
  rw [riaEs_triangle_add huv.le hcont.1.abs hcont.2.abs] at hIE
  have hMW := mul_nonneg hM hW
  nlinarith only [hIE,hI,hII,hMW]

end CriticalCollapse.Ri211
