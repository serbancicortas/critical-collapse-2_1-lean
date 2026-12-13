module

public import CriticalCollapse.Proofs.Ria279.ClippedEnergyBulkSeven
public import CriticalCollapse.Proofs.Ria279.ClippedWeightsSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L157: the literal absolute
energy-error bulk with all three source weights after inserting A1_eps.
The displayed numerical coefficients have no dependence on the clipping seam. -/
theorem r63b3srcClipped_energySource7 {G : Set (ℝ × ℝ)} {Λ c C u v seam K δ : ℝ}
    (huv : u < v) (hv : v < 0) (hseam : u < seam)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hC : 1 ≤ C) (hδ : 0 ≤ δ) (hK : 0 < K)
    (hsmall : C*|u|^2*(|u|/|v|)^(c^2) ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ) (hD0 : G ⊆ D0)
    (hT : clippedDelta7 u v seam ⊆ G)
    (hp : ∀ p ∈ clippedDelta7 u v seam,
      |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ clippedDelta7 u v seam, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ clippedDelta7 u v seam, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hA1 : ∀ q ∈ clippedDelta7 u v seam,
      clippedEnergy7 G (fun p => φ p-phi c p) q.1 q.2 seam ≤ r q*|q.1|^δ)
    (hboundary : K*|u|^(c^2+2) ≤ |v|) :
    let f := fun q => φ q-phi c q
    (∫ s in u..min v seam, ∫ t in s..v,
      (|riaErrorI G r f (s,t)|+|riaErrorII G r f c (s,t)|)) ≤
      16*C*K^(-(c^2))*r (u,v)*|u|^(δ+2-alphaC c)+
      48*C*(r (u,v))^2*|u|^(δ/2)*(|u|/|v|)^(c^2-1/2)+
      8*C*r (u,v)*|u|^(1+δ/2)*Real.sqrt (Real.log (|u|/|v|)) := by
  intro f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hu : u < 0 := huv.trans hv
  have hr2 : ContDiffOn ℝ 2 r G := hs.2.2.2.1.of_le (by norm_num)
  have hgeom := r63b3srcClipped_stepZero7 huv.le hv hC0 (sq_nonneg c) hsmall hs hdata hT hp hq hrr
  have hmon := r63b3srcClipped_radiusMonotone7 hseam.le hs.2.1
    (hr2.of_le (by norm_num)) hT
    (fun p hp' => by have hh := (hgeom p hp').2.2.1; linarith)
    (fun p hp' => le_trans (by norm_num) (hgeom p hp').1)
  have hroot : (u,v) ∈ clippedDelta7 u v seam := ⟨le_rfl,le_min huv.le hseam.le,le_rfl⟩
  have hr0 : 0 ≤ r (u,v) := (hdata.1 _ (hT hroot)).1
  have hgap : v-u ≤ 4*r (u,v) := by linarith only [(hgeom _ hroot).2.2.2.2.1]
  have hrU : r (u,v) ≤ |u| := by
    rw [abs_of_neg hu]
    linarith only [(hgeom _ hroot).2.2.2.2.2,hv,hu]
  let B := r (u,v)*|u|^δ
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hEB : ∀ q ∈ clippedDelta7 u v seam, clippedEnergy7 G f q.1 q.2 seam ≤ B := by
    intro q hqT
    have hq0 : q.1 < 0 := ((le_min_iff.mp hqT.2.1).1.trans hqT.2.2).trans_lt hv
    have habs : |q.1| ≤ |u| := by
      rw [abs_of_neg hq0,abs_of_neg hu]
      linarith only [hqT.1]
    exact (hA1 q hqT).trans (mul_le_mul (hmon q hqT)
      (Real.rpow_le_rpow (abs_nonneg _) habs hδ) (Real.rpow_nonneg (abs_nonneg _) _) hr0)
  have hfa : ∀ t ∈ Icc u v, (∫ s in u..min t seam, (partialU G f (s,t))^2) ≤ B := by
    intro t ht
    have he := hEB (u,t) ⟨le_rfl,le_min ht.1 hseam.le,ht.2⟩
    have hn : 0 ≤ ∫ x in u..t, (partialV G f (u,x))^2 :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
    dsimp only [clippedEnergy7] at he
    linarith only [he,hn]
  have hfb : ∀ s ∈ Icc u (min v seam), (∫ t in s..v, (partialV G f (s,t))^2) ≤ B := by
    intro s hs'
    have he := hEB (s,v) ⟨hs'.1,hs'.2,le_rfl⟩
    have hn : 0 ≤ ∫ x in s..min v seam, (partialU G f (x,v))^2 :=
      intervalIntegral.integral_nonneg hs'.2 (fun _ _ => sq_nonneg _)
    dsimp only [clippedEnergy7] at he
    linarith only [he,hn]
  have hbulk := r63b3srcClipped_energyBulk7 huv hv hseam hc hc1 hC hB hsmall hs hdata hD0 hT
    hp hq hrr hfa hfb
  have hcubic := improveA1_cubic_weight (δ := δ) (abs_pos.mpr hu.ne) (abs_pos.mpr hv.ne)
    hK (sq_nonneg c) hr0 hrU
    (by rw [abs_of_neg hu,abs_of_neg hv]; linarith only [huv]) hboundary
  have hsqrt : Real.sqrt B*Real.sqrt (r (u,v)) = r (u,v)*|u|^(δ/2) :=
    improveA1_sqrt_flux hr0 (abs_nonneg u)
  have hlog := r63b3srcClipped_logWeight7 (L := Real.log (|u|/|v|)) (δ := δ)
    (abs_pos.mpr hu.ne) hr0 hrU hgap
  have hmI := mul_le_mul_of_nonneg_left hcubic (show 0 ≤ 16*C by positivity)
  have hmL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*C by positivity)
  have healpha : c^2*(c^2+1) = alphaC c := rfl
  rw [healpha] at hmI
  dsimp only [B] at hbulk hsqrt ⊢
  rw [show 48*C*r (u,v)*Real.sqrt (r (u,v)*|u|^δ)*Real.sqrt (r (u,v)) =
      48*C*r (u,v)*(Real.sqrt (r (u,v)*|u|^δ)*Real.sqrt (r (u,v))) by ring,hsqrt] at hbulk
  nlinarith only [hbulk,hmI,hmL]

end CriticalCollapse.Ria279
