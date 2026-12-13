module

public import CriticalCollapse.Proofs.RrChainA.ClippedFlux
public import CriticalCollapse.Proofs.Ria279.ClippedEnergySourceSeven

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact Ri211 Ria279

/-- R63B-3, RR-63B-STEPS L167–170: the clipped bulk estimate retains
the flux amplitude. It enters linearly in the cubic term and through
its square root in the two interaction terms. -/
theorem r63b3_clippedEnergyAmplitude {D : Set (ℝ × ℝ)}
    {Λ c C u v seam K d M : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (huv : u < v) (hv : v < 0) (hseam : u < seam)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hC : 1 ≤ C)
    (hd : 0 ≤ d) (hK : 0 < K) (hM : 0 ≤ M)
    (hsmall : C*|u|^2*(|u|/|v|)^(c^2) ≤ 1/64)
    (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hT : clippedDelta7 u v seam ⊆ D)
    (hp : ∀ p ∈ clippedDelta7 u v seam,
      |partialV D r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ clippedDelta7 u v seam, |partialU D r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ clippedDelta7 u v seam, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hA1 : ∀ q ∈ clippedDelta7 u v seam,
      clippedEnergy7 D (fun p => φ p-phi c p) q.1 q.2 seam ≤ M*(r q*|q.1|^d))
    (hboundary : K*|u|^(c^2+2) ≤ |v|) :
    let f := fun q => φ q-phi c q
    clippedEnergy7 D f u v seam ≤
      (∫ t in min v seam..v, (partialV D f (min v seam,t))^2) +
      (16*C*K^(-(c^2))*M*(r (u,v)*|u|^(d+2-alphaC c)) +
      48*C*Real.sqrt M*((r (u,v))^2*|u|^(d/2)*(|u|/|v|)^(c^2-1/2)) +
      8*C*Real.sqrt M*(r (u,v)*|u|^(1+d/2)*Real.sqrt (Real.log (|u|/|v|)))) := by
  intro f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hu := huv.trans hv
  have hgeom := r63b3srcClipped_stepZero7 huv.le hv hC0 (sq_nonneg c) hsmall hs hdata hT hp hq hrr
  have hmon := r63b3srcClipped_radiusMonotone7 hseam.le hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) hT
    (fun p hp' => by linarith only [(hgeom p hp').2.2.1])
    (fun p hp' => le_trans (by norm_num) (hgeom p hp').1)
  have hroot : (u,v) ∈ clippedDelta7 u v seam := ⟨le_rfl,le_min huv.le hseam.le,le_rfl⟩
  have hr0 := (hdata.1 (u,v) (hT hroot)).1
  have hgap : v-u ≤ 4*r (u,v) := by linarith only [(hgeom _ hroot).2.2.2.2.1]
  have hrU : r (u,v) ≤ |u| := by
    rw [abs_of_neg hu]
    have h := (hgeom _ hroot).2.2.2.2.2
    change r (u,v) ≤ 3*(v-u)/4 at h
    linarith only [h,hv,hu]
  let B := M*(r (u,v)*|u|^d)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hEB (q : ℝ × ℝ) (hqT : q ∈ clippedDelta7 u v seam) :
      clippedEnergy7 D f q.1 q.2 seam ≤ B := by
    have hq0 : q.1 < 0 := ((le_min_iff.mp hqT.2.1).1.trans hqT.2.2).trans_lt hv
    have habs : |q.1| ≤ |u| := by
      rw [abs_of_neg hq0,abs_of_neg hu]
      exact neg_le_neg hqT.1
    exact (hA1 q hqT).trans (mul_le_mul_of_nonneg_left (mul_le_mul (hmon q hqT)
      (Real.rpow_le_rpow (abs_nonneg _) habs hd) (Real.rpow_nonneg (abs_nonneg _) _) hr0) hM)
  have hfa (t : ℝ) (ht : t ∈ Icc u v) :
      (∫ s in u..min t seam, (partialU D f (s,t))^2) ≤ B := by
    have he := hEB (u,t) ⟨le_rfl,le_min ht.1 hseam.le,ht.2⟩
    have hn : 0 ≤ ∫ x in u..t, (partialV D f (u,x))^2 :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
    dsimp only [clippedEnergy7] at he
    linarith only [he,hn]
  have hfb (s : ℝ) (hs' : s ∈ Icc u (min v seam)) :
      (∫ t in s..v, (partialV D f (s,t))^2) ≤ B := by
    have he := hEB (s,v) ⟨hs'.1,hs'.2,le_rfl⟩
    have hn : 0 ≤ ∫ x in s..min v seam, (partialU D f (x,v))^2 :=
      intervalIntegral.integral_nonneg hs'.2 (fun _ _ => sq_nonneg _)
    dsimp only [clippedEnergy7] at he
    linarith only [he,hn]
  have hbulk := r63b3srcClipped_energyBulk7 huv hv hseam hc hc1 hC hB hsmall hs hdata hD0 hT
    hp hq hrr hfa hfb
  have hcubic := improveA1_cubic_weight (δ := d) (abs_pos.mpr hu.ne) (abs_pos.mpr hv.ne)
    hK (sq_nonneg c) hr0 hrU
    (by rw [abs_of_neg hu,abs_of_neg hv]; exact neg_le_neg huv.le) hboundary
  have hsqrt : Real.sqrt (r (u,v)*|u|^d)*Real.sqrt (r (u,v)) = r (u,v)*|u|^(d/2) :=
    improveA1_sqrt_flux hr0 (abs_nonneg u)
  have hlog := r63b3srcClipped_logWeight7 (L := Real.log (|u|/|v|)) (δ := d)
    (abs_pos.mpr hu.ne) hr0 hrU hgap
  have hI := mul_le_mul_of_nonneg_left hcubic (show 0 ≤ 16*C*M by positivity)
  have hL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*C*Real.sqrt M by positivity)
  have healpha : c^2*(c^2+1) = alphaC c := rfl
  rw [healpha] at hI
  dsimp only [B] at hbulk
  rw [Real.sqrt_mul hM] at hbulk
  have hII : 48*C*r (u,v)*(Real.sqrt M*Real.sqrt (r (u,v)*|u|^d))*Real.sqrt (r (u,v))*
      (|u|/|v|)^(c^2-1/2) =
      48*C*Real.sqrt M*((r (u,v))^2*|u|^(d/2)*(|u|/|v|)^(c^2-1/2)) := by
    calc
      _ = (48*C*r (u,v)*Real.sqrt M*(|u|/|v|)^(c^2-1/2))*
          (Real.sqrt (r (u,v)*|u|^d)*Real.sqrt (r (u,v))) := by ring
      _ = _ := by rw [hsqrt]; ring
  rw [hII] at hbulk
  have hb := (r63b3_clippedEnergyBalance huv hseam hs hdata hD0 hT).2
  refine hb.trans ?_
  dsimp only [f]
  rw [add_le_add_iff_left]
  nlinarith only [hbulk,hI,hL]

/-- R63B-3, RR-63B-STEPS L168–170: a finite normalized-energy supremum
satisfying the clipped energy inequality admits a bound independent
of its preliminary cutoff-dependent bound. -/
theorem r63b3_energySupremumBound {S : Set ℝ} {F Q : ℝ}
    (hS : S.Nonempty) (hB : BddAbove S) (h0 : ∀ s ∈ S, 0 ≤ s)
    (habs : ∀ s ∈ S, s ≤ F+Q*Real.sqrt (sSup S)+(1/2)*sSup S) :
    ∀ s ∈ S, s ≤ 4*F+4*Q^2 := by
  have hM : 0 ≤ sSup S := by
    obtain ⟨s,hs⟩ := hS
    exact (h0 s hs).trans (le_csSup hB hs)
  have hSup : sSup S ≤ F+Q*Real.sqrt (sSup S)+(1/2)*sSup S :=
    csSup_le hS habs
  have hBound := sq_nonneg (Real.sqrt (sSup S)/2-Q)
  rw [show (Real.sqrt (sSup S)/2-Q)^2 =
      (Real.sqrt (sSup S))^2/4-Q*Real.sqrt (sSup S)+Q^2 by ring,Real.sq_sqrt hM] at hBound
  intro s hs
  have hh := le_csSup hB hs
  linarith only [hSup,hBound,hh]

end CriticalCollapse.RrChainA
