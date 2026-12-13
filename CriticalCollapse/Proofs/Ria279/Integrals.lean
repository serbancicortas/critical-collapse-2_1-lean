module

public import CriticalCollapse.Proofs.Ria279.Kernels
public import CriticalCollapse.Proofs.Ria279.Cubic
public import CriticalCollapse.Proofs.Ria279.Split
public import CriticalCollapse.Proofs.Ria279.Weights

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211

/-- Graph node P:main-proposition-region-i#improve-A1-error-bounds
(arXiv v1 L.1156–1164): all five displayed source error bounds on a compact
centre triangle. The improved radius estimates are the predecessor's
conclusions; A1 is the scalar bootstrap. No forcing bound is a premise. -/
theorem improveA1_errorIntegrals {G : Set (ℝ × ℝ)} {Λ c K uIn C u v δ : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (huIn : uIn < 0) (hC : 1 ≤ C) (hδ : 0 ≤ δ)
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
    (hA1 : ∀ p ∈ G, energy G (fun q => φ q-phi c q) p ≤ r p*|p.1|^δ)
    (huv : u < v) (hroot : (u,v) ∈ G) (hU : |u| ≤ Real.exp (-1)) :
    let f := fun q => φ q-phi c q
    (∫ s in u..v, ∫ t in s..v, |riaErrorI G r f (s,t)|) ≤
        16*C*(r (u,v))^3*|u|^δ*(|u|/|v|)^(c^2) ∧
      (r (u,v))^3*|u|^δ*(|u|/|v|)^(c^2) ≤
        K^(-(c^2))*r (u,v)*|u|^(δ+2-alphaC c) ∧
      (∫ s in u..v, ∫ t in s..v, incomingII G r f c (s,t)) ≤
        32*C*(r (u,v))^2*|u|^(δ/2)*(|u|/|v|)^(c^2-1/2) ∧
      (∫ s in u..v, ∫ t in s..v, outgoingII1 G r f c (s,t)) ≤
        16*C*(r (u,v))^2*|u|^(δ/2)*(|u|/|v|)^(c^2-1/2) ∧
      (∫ s in u..v, ∫ t in s..v, outgoingII2 G r f c (s,t)) ≤
        8*C*Real.sqrt (|Real.log K|+2)*r (u,v)*|u|^(1+δ/2)*Real.sqrt (|Real.log (|u|)|) := by
  intro f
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
  have hGeom := riaEs_source_geometry hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr (u,v) hroot
  have hgap : v-u ≤ 4*r (u,v) := by linarith only [hGeom.2.2.2.2.1]
  have hrU : r (u,v) ≤ |u| := by rw [abs_of_neg hu]; linarith only [hGeom.2.2.2.2.2,hu,hv]
  have hr0 : 0 ≤ r (u,v) := (hdata.1 _ hroot).1
  have hboundary : K*|u|^(c^2+2) ≤ |v| := by rw [abs_of_neg hv]; linarith only [hR.2.2.2]
  let B := r (u,v)*|u|^δ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hEB : ∀ q ∈ centreTriangle u v, energy G f q ≤ B := by
    intro q hqT
    have hq0 : q.1 < 0 := (hqT.2.1.trans hqT.2.2).trans_lt hv
    have habs : |q.1| ≤ |u| := by rw [abs_of_neg hq0,abs_of_neg hu]; linarith only [hqT.1]
    exact (hA1 q (hT hqT)).trans
      (mul_le_mul (hmon.2.1 q hqT) (Real.rpow_le_rpow (abs_nonneg _) habs hδ)
        (Real.rpow_nonneg (abs_nonneg _) _) hr0)
  have ha : ContinuousOn (partialU G f) (centreTriangle u v) :=
    (contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn.mono hT
  have hb : ContinuousOn (partialV G f) (centreTriangle u v) :=
    (contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn.mono hT
  have hfa : ∀ t ∈ Icc u v, (∫ s in u..t, (partialU G f (s,t))^2) ≤ B := by
    intro t ht
    have he := hEB (u,t) ⟨le_rfl,ht.1,ht.2⟩
    have hn : 0 ≤ ∫ x in u..t, (partialV G f (u,x))^2 :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
    dsimp only [energy] at he
    linarith only [he,hn]
  have hfb : ∀ s ∈ Icc u v, (∫ t in s..v, (partialV G f (s,t))^2) ≤ B := by
    intro s hs'
    have he := hEB (s,v) ⟨hs'.1,hs'.2,le_rfl⟩
    have hn : 0 ≤ ∫ x in s..v, (partialU G f (x,v))^2 :=
      intervalIntegral.integral_nonneg hs'.2 (fun _ _ => sq_nonneg _)
    dsimp only [energy] at he
    linarith only [he,hn]
  have hI := improveA1_cubic_integral huv hv hΛ.le hC0 (sq_nonneg c) hB hs hdata hD0 hT
    (fun q hqT => hp q (hT hqT)) (fun q hqT => hq q (hT hqT)) hEB hgap
  refine ⟨by dsimp only [B] at hI; nlinarith only [hI],?_,?_⟩
  · exact improveA1_cubic_weight (abs_pos.mpr hu.ne) (abs_pos.mpr hv.ne) hK
      (sq_nonneg c) hr0 hrU (by rw [abs_of_neg hu,abs_of_neg hv]; linarith only [huv]) hboundary
  have hcont := improveA1_split_continuous c hs.2.1 hD0 hr2 hf hT hz hpos
  have hsplit := improveA1_source_split hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
  let w₁ := fun q : ℝ × ℝ => |q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)*|partialU G f q|
  let w₂ := fun q : ℝ × ℝ => |q.1|^(c^2-1)*|q.2|^(-c^2)*|partialV G f q|
  let w₃ := fun q : ℝ × ℝ => Real.sqrt (|q.1|/|q.2|)*|partialV G f q|
  have huNe : ∀ q ∈ centreTriangle u v, |q.1| ≠ 0 := fun q hq =>
    (abs_pos.mpr ((hq.2.1.trans hq.2.2).trans_lt hv).ne).ne'
  have hvNe : ∀ q ∈ centreTriangle u v, |q.2| ≠ 0 := fun q hq =>
    (abs_pos.mpr (hq.2.2.trans_lt hv).ne).ne'
  have hpowU (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^e) (centreTriangle u v) :=
    continuous_fst.abs.continuousOn.rpow_const (fun q hq => Or.inl (huNe q hq))
  have hpowV (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.2|^e) (centreTriangle u v) :=
    continuous_snd.abs.continuousOn.rpow_const (fun q hq => Or.inl (hvNe q hq))
  have hw₁ : ContinuousOn w₁ (centreTriangle u v) := ((hpowU _).mul (hpowV _)).mul ha.abs
  have hw₂ : ContinuousOn w₂ (centreTriangle u v) := ((hpowU _).mul (hpowV _)).mul hb.abs
  have hw₃ : ContinuousOn w₃ (centreTriangle u v) :=
    (continuous_fst.abs.continuousOn.div continuous_snd.abs.continuousOn hvNe).sqrt.mul hb.abs
  have hmajor : ∀ q ∈ centreTriangle u v,
      incomingII G r f c q ≤ (4*C*r (u,v))*w₁ q ∧
      outgoingII1 G r f c q ≤ (2*C*r (u,v))*w₂ q ∧
      outgoingII2 G r f c q ≤ (2*C)*w₃ q := by
    intro q hqT
    by_cases he : q.1 = q.2
    · have hqe : q = (q.1,q.1) := Prod.ext rfl he.symm
      have hU0 : partialU G f q = 0 := by
        rw [hqe]; exact (hz q.1 ⟨hqT.1,hqT.2.1.trans hqT.2.2⟩).2.2.2.1
      have hV0 : partialV G f q = 0 := by
        rw [hqe]; exact (hz q.1 ⟨hqT.1,hqT.2.1.trans hqT.2.2⟩).2.2.2.2
      simp [incomingII,outgoingII1,outgoingII2,w₁,w₂,w₃,hU0,hV0]
    · have hh := hsplit q (hT hqT) (lt_of_le_of_ne hqT.2.1 he)
      have hm₁ := mul_le_mul_of_nonneg_right (hmon.2.1 q hqT)
        (show 0 ≤ 4*C*w₁ q by dsimp [w₁]; positivity)
      have hm₂ := mul_le_mul_of_nonneg_right (hmon.2.1 q hqT)
        (show 0 ≤ 2*C*w₂ q by dsimp [w₂]; positivity)
      dsimp only [w₁,w₂,w₃] at hm₁ hm₂ ⊢
      exact ⟨by nlinarith only [hh.1,hm₁],by nlinarith only [hh.2.1,hm₂],by nlinarith only [hh.2.2]⟩
  have hi₁ := riaEs_triangle_mono huv.le hcont.1 (continuousOn_const.mul hw₁)
    (fun q hqT => (hmajor q hqT).1)
  have hi₂ := riaEs_triangle_mono huv.le hcont.2.1 (continuousOn_const.mul hw₂)
    (fun q hqT => (hmajor q hqT).2.1)
  have hi₃ := riaEs_triangle_mono huv.le hcont.2.2 (continuousOn_const.mul hw₃)
    (fun q hqT => (hmajor q hqT).2.2)
  simp only [Pi.mul_apply] at hi₁ hi₂ hi₃
  rw [riaEs_triangle_const_mul] at hi₁ hi₂ hi₃
  have hSch₁ := improveA1_incoming_schwarz huv.le hv hc hr0 hB hgap ha hfa
  have hSch₂ := improveA1_outgoing_schwarz huv.le hv hc hr0 hB hgap hb hfb
  have hSch₃ := improveA1_log_schwarz huv.le hv hB hb hfb
  have hsqrt : Real.sqrt B*Real.sqrt (r (u,v)) = r (u,v)*|u|^(δ/2) :=
    improveA1_sqrt_flux hr0 (abs_nonneg u)
  have hm₁ := mul_le_mul_of_nonneg_left hSch₁ (show 0 ≤ 4*C*r (u,v) by positivity)
  have hm₂ := mul_le_mul_of_nonneg_left hSch₂ (show 0 ≤ 2*C*r (u,v) by positivity)
  have hm₃ := mul_le_mul_of_nonneg_left hSch₃ (show 0 ≤ 2*C by positivity)
  have hlog := improveA1_log_factor (δ := δ) (abs_pos.mpr hu.ne) (abs_pos.mpr hv.ne)
    hK hr0 hrU (sub_nonneg.mpr huv.le) hgap hc1.le hU hboundary
  have hmLog := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*C by positivity)
  dsimp only [w₁] at hi₁
  dsimp only [w₂] at hi₂
  dsimp only [w₃] at hi₃
  refine ⟨?_,?_,?_⟩
  · have he : (4*C*r (u,v))*(8*Real.sqrt B*Real.sqrt (r (u,v))*(|u|/|v|)^(c^2-1/2)) =
        32*C*(r (u,v))^2*|u|^(δ/2)*(|u|/|v|)^(c^2-1/2) := by
      calc
        _ = (32*C*r (u,v)*(|u|/|v|)^(c^2-1/2))*(Real.sqrt B*Real.sqrt (r (u,v))) := by ring
        _ = _ := by rw [hsqrt]; ring
    exact hi₁.trans (hm₁.trans_eq he)
  · have he : (2*C*r (u,v))*(8*Real.sqrt B*Real.sqrt (r (u,v))*(|u|/|v|)^(c^2-1/2)) =
        16*C*(r (u,v))^2*|u|^(δ/2)*(|u|/|v|)^(c^2-1/2) := by
      calc
        _ = (16*C*r (u,v)*(|u|/|v|)^(c^2-1/2))*(Real.sqrt B*Real.sqrt (r (u,v))) := by ring
        _ = _ := by rw [hsqrt]; ring
    exact hi₂.trans (hm₂.trans_eq he)
  · dsimp only [B] at hm₃
    nlinarith only [hi₃,hm₃,hmLog]

end CriticalCollapse.Ria279
