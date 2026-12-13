module

public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.LocRi191.BackwardMixed

@[expose] public section

namespace CriticalCollapse.Cond

open Set Geom GammaCe LocRi191

set_option autoImplicit false

/-- Matching the prescribed perturbed radius trace transfers its strictly
positive outgoing derivative to the ambient development, including both endpoints. -/
theorem firstStrip_terminalSlope_of_source {Λ t X eps : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (source : NonCollapsingSolutionData t X eps Λ)
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hCone : ∀ v ∈ Icc t X, (t,v) ∈ D)
    (hr : ∀ v ∈ Icc t X, r (t,v) = source.radiusEps (t,v)) :
    ∀ v ∈ Icc t X, 0 < partialV D r (t,v) := by
  intro v hv
  have hd := trace_hasDerivWithinAt hCone
    (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hCone v hv))
  have hs := trace_hasDerivWithinAt source.coneEps
    (source.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (source.coneEps v hv))
  rw [(uniqueDiffOn_Icc source.hab v hv).eq_deriv _ hd (hs.congr_of_mem hr hv),
    source.dRadius_eq hv]
  exact source.dRadius_pos v hv

/-- The prescribed terminal radius and scalar determine the terminal lapse.
The common normalized lapse at the centre fixes the integration constant. -/
private theorem terminalLapse_eq {D D' : Set (ℝ × ℝ)}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ} {Λ t X : ℝ} (hTop : t < X)
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hSol' : IsDoubleNullSolution 3 Λ D' Ω' r' φ')
    (hCone : ∀ v ∈ Icc t X, (t,v) ∈ D)
    (hCone' : ∀ v ∈ Icc t X, (t,v) ∈ D')
    (hr : ∀ v ∈ Icc t X, r (t,v) = r' (t,v))
    (hφ : ∀ v ∈ Icc t X, φ (t,v) = φ' (t,v))
    (hPositive : ∀ v ∈ Icc t X, 0 < partialV D' r' (t,v))
    (hEndpoint : Ω (t,t) = Ω' (t,t)) :
    ∀ v ∈ Icc t X, Ω (t,v) = Ω' (t,v) := by
  have derivativeEq {f f' : ℝ × ℝ → ℝ}
      (hf : DifferentiableOn ℝ f D) (hf' : DifferentiableOn ℝ f' D')
      (hEq : ∀ v ∈ Icc t X, f (t,v) = f' (t,v)) (v : ℝ) (hv : v ∈ Icc t X) :
      partialV D f (t,v) = partialV D' f' (t,v) :=
    (uniqueDiffOn_Icc hTop v hv).eq_deriv _ (trace_hasDerivWithinAt hCone (hf _ (hCone v hv)))
      ((trace_hasDerivWithinAt hCone' (hf' _ (hCone' v hv))).congr_of_mem hEq hv)
  have hrV := derivativeEq (hSol.2.2.2.1.differentiableOn (by norm_num))
    (hSol'.2.2.2.1.differentiableOn (by norm_num)) hr
  have hφV := derivativeEq (hSol.2.2.2.2.1.differentiableOn (by norm_num))
    (hSol'.2.2.2.2.1.differentiableOn (by norm_num)) hφ
  have hPos : ∀ v ∈ Icc t X, 0 < partialV D r (t,v) := fun v hv =>
    hrV v hv ▸ hPositive v hv
  let f := fun v => Real.log (Ω (t,v) / partialV D r (t,v))
  let g := fun v => Real.log (Ω' (t,v) / partialV D' r' (t,v))
  have df (v : ℝ) (hv : v ∈ Icc t X) : HasDerivWithinAt f
      (r' (t,v) * (partialV D' φ' (t,v))^2 / partialV D' r' (t,v)) (Icc t X) v := by
    have h := solution_logGamma_derivative hSol hCone hPos hv
    rwa [hr v hv, hrV v hv, hφV v hv] at h
  have dg (v : ℝ) (hv : v ∈ Icc t X) : HasDerivWithinAt g
      (r' (t,v) * (partialV D' φ' (t,v))^2 / partialV D' r' (t,v)) (Icc t X) v :=
    solution_logGamma_derivative hSol' hCone' hPositive hv
  have hBase : f t = g t := by
    dsimp only [f, g]
    rw [hEndpoint, hrV t ⟨le_rfl, hTop.le⟩]
  have hLogs : ∀ v ∈ Icc t X, f v = g v :=
    eq_of_has_deriv_right_eq
      (fun v hv => (df v (Ico_subset_Icc_self hv)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hv))
      (fun v hv => (dg v (Ico_subset_Icc_self hv)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hv))
      (fun v hv => (df v hv).continuousWithinAt)
      (fun v hv => (dg v hv).continuousWithinAt) hBase
  intro v hv
  have hq := Real.log_injOn_pos
    (div_pos (hSol.2.2.2.2.2.1 _ (hCone v hv)) (hPos v hv))
    (div_pos (hSol'.2.2.2.2.2.1 _ (hCone' v hv)) (hPositive v hv))
    (hLogs v hv)
  rw [hrV v hv] at hq
  exact (div_left_inj' (hPositive v hv).ne').mp hq

/-- On the full mixed polygon the normalized centre and the two terminal
traces determine all three fields of a prescribed solution. -/
theorem firstStrip_mixedSolution_eq {Λ a t w : ℝ} (hΛ : Λ < 0) (ha : a < t) (hw : t < w)
    {D : Set (ℝ × ℝ)} (hD : D = kM a t w) {f : ℝ → ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ) (hs' : IsDoubleNullSolution 3 Λ D Ω' r' φ')
    (hc : HasCenterData D f Ω r φ) (hc' : HasCenterData D f Ω' r' φ')
    (htr : ∀ v, (t,v) ∈ D → r (t,v) = r' (t,v) ∧ φ (t,v) = φ' (t,v))
    (hpos : ∀ p ∈ D, 0 < partialV D r' p) :
    EqOn Ω Ω' D ∧ EqOn r r' D ∧ EqOn φ φ' D := by
  subst D
  have cone (v : ℝ) (hv : v ∈ Icc t w) : (t,v) ∈ kM a t w := ⟨ha.le,le_rfl,hv⟩
  have centre (s : ℝ) (hs : s ∈ Icc a t) : (s,s) ∈ kM a t w :=
    ⟨hs.1,hs.2,le_rfl,hs.2.trans hw.le⟩
  have off {O R P : ℝ × ℝ → ℝ} (h : HasCenterData (kM a t w) f O R P)
      (p : ℝ × ℝ) (hp : p ∈ kM a t w) (hne : p.1 ≠ p.2) : 0 < R p :=
    lt_of_le_of_ne (h.1 p hp).1 (fun heq => hne ((h.1 p hp).2.mp heq.symm))
  have hct := cone t ⟨le_rfl,hw.le⟩
  have hO := terminalLapse_eq hw hs hs' cone cone
    (fun v hv => (htr v (cone v hv)).1) (fun v hv => (htr v (cone v hv)).2)
    (fun v hv => hpos _ (cone v hv))
    ((hc.2 _ hct rfl).2.2.2.2.1.trans (hc'.2 _ hct rfl).2.2.2.2.1.symm)
  exact Bnc181.bnc04p_core hΛ ha hw (gtContU_solution_two hs) (gtContU_solution_two hs')
    (off hc) (off hc') (fun s h => (hc.1 _ (centre s h)).2.mpr rfl)
    (fun s h => (hc'.1 _ (centre s h)).2.mpr rfl) (fun s h => (hc.2 _ (centre s h) rfl).1)
    (fun s h => (hc'.2 _ (centre s h) rfl).1) (fun s h => (hc.2 _ (centre s h) rfl).2.2.2.2.1)
    (fun s h => (hc'.2 _ (centre s h) rfl).2.2.2.2.1) (fun s h => (hc.2 _ (centre s h) rfl).2.1)
    (fun s h => (hc'.2 _ (centre s h) rfl).2.1) (fun v hv => ⟨hO v hv,htr v (cone v hv)⟩)

/-- The mixed uniqueness theorem compares two developments with different
data representatives once their actual terminal radius and scalar agree.
It applies on all of the mixed domain, including the first strip. -/
theorem firstStrip_developments_eq {Λ uIn t X : ℝ} (hΛ : Λ < 0)
    (hu : uIn < t) (hTop : t < X)
    {a : ℝ → ℝ} {O R P O' R' P' : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a O R P)
    (e : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a O' R' P')
    (hd : kM uIn t X ⊆ d.domain) (he : kM uIn t X ⊆ e.domain)
    (hr : ∀ v ∈ Icc t X, d.radius (t,v) = e.radius (t,v))
    (hφ : ∀ v ∈ Icc t X, d.scalar (t,v) = e.scalar (t,v))
    (hPositive : ∀ v ∈ Icc t X, 0 < partialV e.domain e.radius (t,v)) :
    d.domain = e.domain ∧ EqOn d.lapse e.lapse (kM uIn t X) ∧
    EqOn d.radius e.radius (kM uIn t X) ∧
    EqOn d.scalar e.scalar (kM uIn t X) := by
  let K := kM uIn t X
  have hUnique := gtContU_uniqueDiff_kM hu hTop
  have hCone (v : ℝ) (hv : v ∈ Icc t X) : (t,v) ∈ K :=
    ⟨hu.le, le_rfl, hv.1, hv.2⟩
  have hCenter (s : ℝ) (hs : s ∈ Icc uIn t) : (s,s) ∈ K :=
    ⟨hs.1, hs.2, le_rfl, hs.2.trans hTop.le⟩
  have centerRows {Of Rf Pf : ℝ × ℝ → ℝ}
      (f : BackwardDevelopment 3 Λ K (dataM uIn t X) centerLine a Of Rf Pf)
      (hf : K ⊆ f.domain) (s : ℝ) (hs : s ∈ Icc uIn t) :
      f.radius (s,s) = 0 ∧ partialV K f.radius (s,s) = 1/2 ∧
      f.lapse (s,s) = 1 ∧ f.scalar (s,s) = a s := by
    obtain ⟨hr₀, hr₁, hO, hP⟩ := f.centre (s,s) ⟨hf (hCenter s hs), rfl⟩
    have hDerivative := Model2.partialV_subset hf hUnique (hCenter s hs)
      (f.solution.2.2.2.1.differentiableOn (by norm_num) _ (hf (hCenter s hs)))
    exact ⟨hr₀, hDerivative.trans hr₁, hO, hP⟩
  have ht : t ∈ Icc uIn t := ⟨hu.le, le_rfl⟩
  have hEndpoint := (centerRows d hd t ht).2.2.1.trans (centerRows e he t ht).2.2.1.symm
  have hO := terminalLapse_eq hTop d.solution e.solution
    (fun v hv => hd (hCone v hv)) (fun v hv => he (hCone v hv)) hr hφ hPositive hEndpoint
  refine ⟨(Subset.antisymm d.sub hd).trans (Subset.antisymm e.sub he).symm, ?_⟩
  exact Bnc181.bnc04p_core hΛ hu hTop
    (gtContU_solution_two (Model2.isDoubleNullSolution_mono d.solution hd hUnique))
    (gtContU_solution_two (Model2.isDoubleNullSolution_mono e.solution he hUnique))
    (fun p hp hoff => d.positive p (hd hp) hoff)
    (fun p hp hoff => e.positive p (he hp) hoff)
    (fun s hs => (centerRows d hd s hs).1) (fun s hs => (centerRows e he s hs).1)
    (fun s hs => (centerRows d hd s hs).2.1) (fun s hs => (centerRows e he s hs).2.1)
    (fun s hs => (centerRows d hd s hs).2.2.1) (fun s hs => (centerRows e he s hs).2.2.1)
    (fun s hs => (centerRows d hd s hs).2.2.2) (fun s hs => (centerRows e he s hs).2.2.2)
    (fun v hv => ⟨hO v hv, hr v hv, hφ v hv⟩)

end CriticalCollapse.Cond
