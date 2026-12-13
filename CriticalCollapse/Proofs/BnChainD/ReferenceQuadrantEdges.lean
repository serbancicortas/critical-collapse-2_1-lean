module

public import CriticalCollapse.Proofs.BnChainD.QuadrantConvergence
public import CriticalCollapse.Proofs.B03265.CornerGeometry
public import CriticalCollapse.Proofs.CextO2.OldEdges
public import CriticalCollapse.Proofs.Pers259.ConeTrace

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology AxcK3Verified AxcGeo2 AxcLip AxcEU GtCt14

/-- Graph node BNC09-06. The uniform reference
quadrant bounds give the full H-E edge data used in AXC uniqueness.
The scalar primitives are the actual traces and the two corner slopes
are the frozen signed coordinate slopes of the reference radius. -/
theorem bnc0906_reference_quadrant_edges {η a b C : ℝ}
    {r ω φ : ℝ × ℝ → ℝ} (hη : 0 < η) (ha : 0 < a) (hb : 0 < b)
    (hr : ContDiffOn ℝ 2 r (quadrant η))
    (hω : ContDiffOn ℝ 1 ω (quadrant η))
    (hφ : ContDiffOn ℝ 1 φ (quadrant η))
    (br : JetDist 2 (quadrant η) r (fun _ => 0) C)
    (bω : JetDist 1 (quadrant η) ω (fun _ => 0) C)
    (bφ : JetDist 1 (quadrant η) φ (fun _ => 0) C)
    (hz : r (0,0) = 0)
    (hA : partialV (quadrant η) r (0,0) = a)
    (hB : partialU (quadrant η) r (0,0) = b) :
    ∃ e : Edges, HasEdgeData e η a b (max 1 C) ∧ HasIFEdges η e r ω φ := by
  let I := Icc 0 η
  let Q := quadrant η
  let e : Edges := {
    r₁ := fun t => r (t,0)
    r₂ := fun t => r (0,t)
    ω₁ := fun t => ω (t,0)
    ω₂ := fun t => ω (0,t)
    p₁ := fun t => scalarP η φ (t,0)
    q₂ := fun t => scalarQ η φ (0,t) }
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl,hη.le⟩
  have hL : MapsTo (fun t : ℝ => (t,0)) I Q := fun _ ht => ⟨ht,h0⟩
  have hR : MapsTo (fun t : ℝ => (0,t)) I Q := fun _ ht => ⟨h0,ht⟩
  have hI := uniqueDiffOn_Icc hη
  have hQ := Bnc181.uniqueDiffOn_quadrant hη
  have du {F : ℝ × ℝ → ℝ} (hF : DifferentiableOn ℝ F Q) {t : ℝ} (ht : t ∈ I) :
      derivWithin (fun x => F (x,0)) I t = partialU Q F (t,0) :=
    (B03265.bnc0903_horizontal_deriv h0 (hF _ (hL ht))).derivWithin (hI t ht)
  have dv {F : ℝ × ℝ → ℝ} (hF : DifferentiableOn ℝ F Q) {t : ℝ} (ht : t ∈ I) :
      derivWithin (fun x => F (0,x)) I t = partialV Q F (0,t) :=
    (B03265.bnc0903_vertical_deriv h0 (hF _ (hR ht))).derivWithin (hI t ht)
  have hC : C ≤ max 1 C := le_max_right _ _
  have u0 : partialU (quadrant η) (fun _ => 0) = fun _ => 0 := by
    funext z
    simp [partialU]
  have v0 : partialV (quadrant η) (fun _ => 0) = fun _ => 0 := by
    funext z
    simp [partialV]
  refine ⟨e,?_,⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩⟩
  refine ⟨hη,ha,hb,le_max_left _ _,
    hr.comp (by fun_prop) hL,hr.comp (by fun_prop) hR,
    hω.comp (by fun_prop) hL,hω.comp (by fun_prop) hR,hz,hz,rfl,
    (du (hr.differentiableOn (by norm_num)) h0).trans hB,
    (dv (hr.differentiableOn (by norm_num)) h0).trans hA,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have H : |iteratedDerivWithin 2 (fun x => r (x,0)) I t| ≤ max 1 C := by
      rw [CextO2.secondWithin_horizontalTrace hQ hI hr hL ht]
      change |partialU Q (partialU Q r) (t,0)| ≤ max 1 C
      simpa only [u0,sub_zero] using ((br.2.1.2.1) (t,0) (hL ht)).trans hC
    simpa only [e,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using H
  · intro t ht
    have H : |iteratedDerivWithin 2 (fun x => r (0,x)) I t| ≤ max 1 C := by
      rw [Pers259.secondWithin_verticalTrace hQ hI hr hR ht]
      change |partialV Q (partialV Q r) (0,t)| ≤ max 1 C
      simpa only [v0,sub_zero] using ((br.2.2.2.2) (0,t) (hR ht)).trans hC
    simpa only [e,iteratedDerivWithin_succ,iteratedDerivWithin_zero] using H
  · intro t ht
    simpa [e] using (bω.zero (t,0) (hL ht)).trans hC
  · intro t ht
    simpa [e] using (bω.zero (0,t) (hR ht)).trans hC
  · intro t ht
    change |-partialU Q φ (t,0)| ≤ max 1 C
    simpa only [u0,sub_zero,abs_neg] using (bφ.2.1 (t,0) (hL ht)).trans hC
  · intro t ht
    change |partialV Q φ (0,t)| ≤ max 1 C
    simpa only [v0,sub_zero] using (bφ.2.2 (0,t) (hR ht)).trans hC
  · exact ⟨fun t => φ (t,0),fun t => φ (0,t),
      hφ.comp (by fun_prop) hL,hφ.comp (by fun_prop) hR,rfl,
      fun _ ht => congrArg Neg.neg (du (hφ.differentiableOn one_ne_zero) ht).symm,
      fun _ ht => (dv (hφ.differentiableOn one_ne_zero) ht).symm⟩

/-- Graph node BNC09-06. Quadrant compactness
and AXC uniqueness identify the whole sequence using the actual reference
edge functions. The common cutoff is fixed using the same uniform bound
as the quadrant extraction. The edge limits include the scalar value
needed to fix the additive constant. -/
theorem bnc0906_quadrant_c1_of_reference_edges
    {η a b c C Λ : ℝ} {rn ωn φn : ℕ → ℝ × ℝ → ℝ} {r ω φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hsize : η ≤ AxcEU2.analyticCutoff a b (max 1 C) |Λ| (max 1 C)
      (|Λ|/2*Real.exp C*C+C^2+|Λ|/2*Real.exp C))
    (hrn : ∀ n, ContDiffOn ℝ 3 (rn n) (quadrant η))
    (hωn : ∀ n, ContDiffOn ℝ 2 (ωn n) (quadrant η))
    (hφn : ∀ n, ContDiffOn ℝ 2 (φn n) (quadrant η))
    (hbr : ∀ n, JetDist 3 (quadrant η) (rn n) (fun _ => 0) C)
    (hbω : ∀ n, JetDist 2 (quadrant η) (ωn n) (fun _ => 0) C)
    (hbφ : ∀ n, JetDist 2 (quadrant η) (φn n) (fun _ => 0) C)
    (hIF : ∀ n, IsIFSolution η Λ (rn n) (ωn n) (φn n))
    (hlinear : ∀ n, ∀ z ∈ quadrant η, c*(z.1+z.2) ≤ rn n z)
    (hr : ContDiffOn ℝ 2 r (quadrant η))
    (hω : ContDiffOn ℝ 1 ω (quadrant η))
    (hφ : ContDiffOn ℝ 1 φ (quadrant η))
    (br : JetDist 2 (quadrant η) r (fun _ => 0) C)
    (bω : JetDist 1 (quadrant η) ω (fun _ => 0) C)
    (bφ : JetDist 1 (quadrant η) φ (fun _ => 0) C)
    (hz : r (0,0) = 0)
    (hA : partialV (quadrant η) r (0,0) = a)
    (hB : partialU (quadrant η) r (0,0) = b)
    (hIF₀ : IsIFSolution η Λ r ω φ)
    (hdata : ∀ t ∈ Icc 0 η,
      Tendsto (fun n => rn n (t,0)) atTop (𝓝 (r (t,0))) ∧
      Tendsto (fun n => rn n (0,t)) atTop (𝓝 (r (0,t))) ∧
      Tendsto (fun n => ωn n (t,0)) atTop (𝓝 (ω (t,0))) ∧
      Tendsto (fun n => ωn n (0,t)) atTop (𝓝 (ω (0,t))) ∧
      Tendsto (fun n => scalarP η (φn n) (t,0)) atTop (𝓝 (scalarP η φ (t,0))) ∧
      Tendsto (fun n => scalarQ η (φn n) (0,t)) atTop (𝓝 (scalarQ η φ (0,t))) ∧
      Tendsto (fun n => φn n (0,t)) atTop (𝓝 (φ (0,t)))) :
    UniformJetLimit 2 (quadrant η) rn r ∧
      UniformJetLimit 1 (quadrant η) ωn ω ∧ UniformJetLimit 1 (quadrant η) φn φ := by
  obtain ⟨e,he,htrace⟩ := bnc0906_reference_quadrant_edges hη ha hb hr hω hφ
    br bω bφ hz hA hB
  have br' : JetDist 1 (quadrant η) r (fun _ => 0) C :=
    ⟨br.1,br.2.1.zero,br.2.2.zero⟩
  exact bnc0906_quadrant_c1_convergence he hΛ hη le_rfl hc hC
    (by rwa [max_eq_left (le_max_right 1 C)])
    hrn hωn hφn hbr hbω hbφ hIF hlinear hφ br' bω bφ hIF₀ htrace hdata

end CriticalCollapse.BnChainD
