module

public import CriticalCollapse.Model.PartialU
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set Filter Topology

/-- For a continuous outgoing jet whose interior incoming derivative is
continuous through the boundary, the within-domain Fréchet derivative,
whenever it exists, has the same incoming component. Parallel secants
approach even a corner along which the horizontal fibre is a singleton. -/
theorem boundaryMixedPartial_of_hasFDeriv
    {G : Set (ℝ × ℝ)} {f K : ℝ × ℝ → ℝ} (hG : Convex ℝ G)
    (hInt : (interior G).Nonempty) (hf : ContinuousOn f G)
    (hDiff : ∀ q ∈ interior G, HasDerivAt (fun x => f (x,q.2)) (K q) q.1)
    {p : ℝ × ℝ} (hp : p ∈ G) (hK : ContinuousWithinAt K G p)
    {L : (ℝ × ℝ) →L[ℝ] ℝ} (hL : HasFDerivWithinAt f L G p) :
    L (1,0) = K p := by
  obtain ⟨q,hq⟩ := hInt
  let e : ℝ × ℝ := (1,0)
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hq)
  let d := r/2
  have hd : 0 < d := half_pos hr
  have hq' : q+d • e ∈ interior G := hB (by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    simpa [e,d,Prod.norm_def] using (half_lt_self hr))
  let A := fun t : ℝ => p+t • (q-p)
  let B := fun t : ℝ => p+t • (q+d • e-p)
  have hAI (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : A t ∈ interior G :=
    hG.add_smul_sub_mem_interior hp hq ⟨ht.1, ht.2.le⟩
  have hBI (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : B t ∈ interior G :=
    hG.add_smul_sub_mem_interior hp hq' ⟨ht.1, ht.2.le⟩
  have hGeom (t : ℝ) : B t = A t+(t*d) • e := by
    dsimp [A,B]
    module
  let l := 𝓝[Ioo (0:ℝ) 1] (0:ℝ)
  have hl : l.NeBot := by
    dsimp [l]
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨le_rfl,zero_le_one⟩
  have hmem : ∀ᶠ t in l, t ∈ Ioo (0:ℝ) 1 := self_mem_nhdsWithin
  have hRay (y : ℝ × ℝ) (hy : y ∈ interior G) :
      Tendsto (fun t : ℝ => (f (p+t • (y-p))-f p)/t) l (𝓝 (L (y-p))) := by
    have hMap : MapsTo (fun t : ℝ => p+t • (y-p)) (Ioo (0:ℝ) 1) G := by
      intro t ht
      exact interior_subset (hG.add_smul_sub_mem_interior hp hy ⟨ht.1, ht.2.le⟩)
    have hAffine : HasDerivAt (fun t : ℝ => p+t • (y-p)) (y-p) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).smul_const (y-p)).const_add p)
    have hh := (show HasFDerivWithinAt f L G ((fun t : ℝ => p+t • (y-p)) 0) by simpa using hL)
    have hs := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioo 0 1 by simp)).mp
      (hh.comp_hasDerivWithinAt 0 hAffine.hasDerivWithinAt hMap)
    change Tendsto (slope (f ∘ fun t : ℝ => p+t • (y-p)) 0)
      l (𝓝 (L (y-p))) at hs
    exact hs.congr (fun t => by rw [slope_def_field]; simp)
  have hsec : Tendsto (fun t : ℝ => (f (B t)-f (A t))/(t*d)) l (𝓝 (L e)) := by
    have hh := ((hRay _ hq').sub (hRay _ hq)).div_const d
    have hlinear : (L (q+d • e-p)-L (q-p))/d = L e := by
      rw [← map_sub]
      have : q+d • e-p-(q-p) = d • e := by abel
      rw [this,map_smul,smul_eq_mul,mul_div_cancel_left₀ _ hd.ne']
    rw [hlinear] at hh
    convert hh using 1
    ext t
    simp only [A,B,div_sub_div_same,div_div]
    ring
  have hSeg (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      MapsTo (fun z : ℝ => A t+z • e) (Icc 0 (t*d)) (interior G) := by
    intro z hz
    have htD := mul_pos ht.1 hd
    have h := hG.interior (hAI t ht) (hBI t ht)
      (show 0 ≤ 1-z/(t*d) by rw [sub_nonneg,div_le_one htD]; exact hz.2)
      (div_nonneg hz.1 htD.le) (sub_add_cancel 1 (z/(t*d)))
    rw [hGeom] at h
    have heq : (1-z/(t*d)) • A t+(z/(t*d)) • (A t+(t*d) • e) = A t+z • e := by
      rw [smul_add (z/(t*d)) (A t) ((t*d) • e),smul_smul,div_mul_cancel₀ _ htD.ne',
        ← add_assoc,← add_smul,
        sub_add_cancel,one_smul]
    rw [heq] at h
    exact h
  have hMVT (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      ∃ z ∈ Ioo (0:ℝ) (t*d), K (A t+z • e) = (f (B t)-f (A t))/(t*d) := by
    have htD := mul_pos ht.1 hd
    have hC : ContinuousOn (fun z : ℝ => f (A t+z • e)) (Icc 0 (t*d)) :=
      hf.comp (by fun_prop) (fun z hz => interior_subset (hSeg t ht hz))
    have hD (z : ℝ) (hz : z ∈ Ioo 0 (t*d)) :
        HasDerivAt (fun z : ℝ => f (A t+z • e)) (K (A t+z • e)) z := by
      have hh := hDiff _ (hSeg t ht (Ioo_subset_Icc_self hz))
      have h1 : HasDerivAt (fun z : ℝ => (A t).1+z) 1 z :=
        (hasDerivAt_id z).const_add _
      have hh' : HasDerivAt (fun x => f (x,(A t).2)) (K (A t+z • e)) ((A t).1+z) := by
        simpa [e,Prod.smul_mk] using hh
      have hpath (x : ℝ) : A t+x • e = ((A t).1+x,(A t).2) := by
        ext <;> simp [e,Prod.smul_mk]
      simpa only [hpath,Function.comp_def,mul_one] using hh'.comp z h1
    obtain ⟨z,hz,hzEq⟩ := exists_hasDerivAt_eq_slope _ _ htD hC hD
    exact ⟨z,hz,by simpa [← hGeom t] using hzEq⟩
  classical
  let z := fun t : ℝ => if ht : t ∈ Ioo (0:ℝ) 1 then (hMVT t ht).choose else 0
  have hz₁ : ∀ᶠ t in l, 0 ≤ z t := hmem.mono fun t ht => by
    simp only [z,dite_eq_left ht]
    exact (hMVT t ht).choose_spec.1.1.le
  have hz₂ : ∀ᶠ t in l, z t ≤ t*d := hmem.mono fun t ht => by
    simp only [z,dite_eq_left ht]
    exact (hMVT t ht).choose_spec.1.2.le
  have ht₀ : Tendsto (fun t : ℝ => t) l (𝓝 0) := nhdsWithin_le_nhds
  have hz₀ : Tendsto z l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ht₀.mul_const d) hz₁ hz₂
  have hZ : Tendsto (fun t => A t+z t • e) l (𝓝[G] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hmem.mono (fun t ht => ?_)⟩
    · have hA : ContinuousAt A 0 := by fun_prop
      have hh := (hA.tendsto.comp ht₀).add (hz₀.smul_const e)
      simpa [A] using hh
    · have hzI : z t ∈ Ioo (0:ℝ) (t*d) := by
        simp only [z,dite_eq_left ht]
        exact (hMVT t ht).choose_spec.1
      exact interior_subset (hSeg t ht (Ioo_subset_Icc_self hzI))
  have hlim := (show Tendsto K (𝓝[G] p) (𝓝 (K p)) from hK).comp hZ
  have heq : (fun t => K (A t+z t • e)) =ᶠ[l] (fun t => (f (B t)-f (A t))/(t*d)) :=
    hmem.mono fun t ht => by
      change K (A t+z t • e) = (f (B t)-f (A t))/(t*d)
      simp only [z,dite_eq_left ht]
      exact (hMVT t ht).choose_spec.2
  exact tendsto_nhds_unique hsec (hlim.congr' heq)

/-- The manuscript-order mixed estimate follows from the continuous wave-order
jet, without requiring a fourth pure outgoing derivative of the solution. -/
theorem boundaryMixedPartial_bound
    {G : Set (ℝ × ℝ)} {f K : ℝ × ℝ → ℝ} (hG : Convex ℝ G)
    (hInt : (interior G).Nonempty) (hf : ContinuousOn f G)
    (hDiff : ∀ q ∈ interior G, HasDerivAt (fun x => f (x,q.2)) (K q) q.1)
    {p : ℝ × ℝ} (hp : p ∈ G) (hK : ContinuousWithinAt K G p) {M : ℝ}
    (hM : |K p| ≤ M) : |partialU G f p| ≤ M := by
  by_cases h : DifferentiableWithinAt ℝ f G p
  · rw [partialU, boundaryMixedPartial_of_hasFDeriv hG hInt hf hDiff hp hK h.hasFDerivWithinAt]
    exact hM
  · simpa [partialU, fderivWithin_zero_of_not_differentiableWithinAt h] using
      (abs_nonneg (K p)).trans hM

end CriticalCollapse.RrChainA
