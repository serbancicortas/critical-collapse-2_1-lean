module

public import CriticalCollapse.Proofs.BnChainD.ActualCornerIntegral
public import CriticalCollapse.Proofs.BnChainD.ReflectedEdgeLimits
public import CriticalCollapse.Proofs.BnChainD.QuadrantJetUpgrade
public import CriticalCollapse.Proofs.BnChainD.WindowAssembly

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology AxcGeo2 AxcK3Verified Bnc04b Bnc04d GGGou2 GtCt14

/-- Graph node BNC09-06. For the actual moving
corners, the two closed-edge jet limits identify the C1 limit by AXC
uniqueness. The same limits supply the initial rows of the second-order
system on the fixed null quadrant. This gives the C3 radius and C2
log-lapse and scalar limits required by the translated window assembly. -/
theorem bnc0906_actual_quadrant_jets_from_reflected_edges
    {ι : Type*} {Λ η C m B : ℝ} {i₀ : ι} {i : ℕ → ι}
    {D : ι → Set (ℝ × ℝ)} {c : ι → ℝ}
    {Ω r φ : ι → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hC : 0 ≤ C)
    (hsize : η ≤ AxcEU2.analyticCutoff (1/2) (1/2) (max 1 C) |Λ| (max 1 C)
      (|Λ|/2*Real.exp C*C+C^2+|Λ|/2*Real.exp C))
    (hm : (1:ℝ)/4 ≤ m)
    (hsmall : Ready141.gtCtAxc2bFlatFactor*(B/m)^3 ≤ 1/2)
    (hs : ∀ j, IsDoubleNullSolution 2 Λ (D j) (Ω j) (r j) (φ j))
    (hmap : ∀ j, MapsTo (bnc0906Translate (c j)) (quadrant η) (D j))
    (hv : ∀ j, r j (c j,c j) = 0 ∧
      partialU (D j) (r j) (c j,c j) = -(1/2 : ℝ) ∧
      partialV (D j) (r j) (c j,c j) = 1/2)
    (hlower : ∀ j, ∀ z ∈ quadrant η,
      (1/4 : ℝ)*(z.1+z.2) ≤ r j (bnc0906Translate (c j) z)) :
    let T := quadrant η
    let Q := bncQuadrant 0 η
    let τ := fun j => bnc0906Translate (c j)
    let shift := fun j (p : ℝ × ℝ) => (p.1+c j,p.2+c j)
    let ω := fun j p => Real.log (Ω j p)
    let L := Icc 0 η ×ˢ ({0} : Set ℝ)
    let R := ({0} : Set ℝ) ×ˢ Icc 0 η
    (∀ j, CornerGeometry 0 η (r j ∘ shift j) m B) →
    (∀ j, JetDist 3 T (r j ∘ τ j) (fun _ => 0) C ∧
      JetDist 2 T (ω j ∘ τ j) (fun _ => 0) C ∧
      JetDist 2 T (φ j ∘ τ j) (fun _ => 0) C) →
    (∀ w : List Bool, w.length ≤ 2 →
      TendstoUniformlyOn (fun k => wordPartial T w (r (i k) ∘ τ (i k)))
        (wordPartial T w (r i₀ ∘ τ i₀)) atTop L ∧
      TendstoUniformlyOn (fun k => wordPartial T w (ω (i k) ∘ τ (i k)))
        (wordPartial T w (ω i₀ ∘ τ i₀)) atTop L ∧
      TendstoUniformlyOn (fun k => wordPartial T w (φ (i k) ∘ τ (i k)))
        (wordPartial T w (φ i₀ ∘ τ i₀)) atTop L) →
    (∀ j ≤ 2,
      TendstoUniformlyOn (fun k => wordPartial T (List.replicate j false) (r (i k) ∘ τ (i k)))
        (wordPartial T (List.replicate j false) (r i₀ ∘ τ i₀)) atTop R ∧
      TendstoUniformlyOn (fun k => wordPartial T (List.replicate j false) (ω (i k) ∘ τ (i k)))
        (wordPartial T (List.replicate j false) (ω i₀ ∘ τ i₀)) atTop R ∧
      TendstoUniformlyOn (fun k => wordPartial T (List.replicate j false) (φ (i k) ∘ τ (i k)))
        (wordPartial T (List.replicate j false) (φ i₀ ∘ τ i₀)) atTop R) →
    UniformJetLimit 3 Q (fun k => r (i k) ∘ shift (i k)) (r i₀ ∘ shift i₀) ∧
    UniformJetLimit 2 Q (fun k => ω (i k) ∘ shift (i k)) (ω i₀ ∘ shift i₀) ∧
    UniformJetLimit 2 Q (fun k => φ (i k) ∘ shift (i k)) (φ i₀ ∘ shift i₀) := by
  intro T Q τ shift ω L R hgeo hb hL hR
  obtain ⟨lr,lω,lφ⟩ := bnc0906_quadrant_c1_of_actual_corners
    hΛ hη hC hsize hs hmap hv hlower hb
    ⟨(hL [] (by decide)).1,(hL [] (by decide)).2.1⟩
    ⟨(hR 0 (by decide)).1,(hR 0 (by decide)).2.1⟩
    (hR 0 (by decide)).2.2 (hL [true] (by decide)).2.2 (hR 1 (by decide)).2.2
  let reflect := bnc0906Translate 0
  have hreflect : MapsTo reflect Q T := by
    intro p hp
    exact ⟨⟨by dsimp [reflect,bnc0906Translate]; linarith [hp.1.2],
      by dsimp [reflect,bnc0906Translate]; linarith [hp.1.1]⟩,
      by simpa [reflect,bnc0906Translate] using hp.2⟩
  have hcomp (j : ι) : τ j ∘ reflect = shift j := by
    funext p
    exact Prod.ext (by dsimp [τ,reflect,shift,bnc0906Translate]; ring)
      (by dsimp [τ,reflect,shift,bnc0906Translate]; ring)
  have hu := (bnc0904_closed_calculus 0 hη).1
  have hT := Bnc181.uniqueDiffOn_quadrant hη
  have hfixed (j : ι) :
      IsDoubleNullSolution 2 Λ Q (Ω j ∘ shift j) (r j ∘ shift j) (φ j ∘ shift j) := by
    have hsub : B03265.cornerNullRectangle (c j) η η ⊆ D j := by
      intro p hp
      have hz : (c j-p.1,p.2-c j) ∈ T :=
        ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,
          ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
      have he : τ j (c j-p.1,p.2-c j) = p :=
        Prod.ext (by dsimp [τ,bnc0906Translate]; ring)
          (by dsimp [τ,bnc0906Translate]; ring)
      exact he ▸ hmap j hz
    exact bnc0906_fixed_null_corner_solution (Model2.isDoubleNullSolution_mono (hs j) hsub
      ((uniqueDiffOn_Icc (by linarith : c j-η < c j)).prod
        (uniqueDiffOn_Icc (by linarith : c j < c j+η))))
  have reg {F : ι → ℝ × ℝ → ℝ} {q : ℕ}
      (hF : ∀ j, ContDiffOn ℝ q (F j) (D j)) (j : ι) :
      ContDiffOn ℝ q (F j ∘ τ j) T :=
    (hF j).comp (by unfold τ bnc0906Translate; fun_prop) (hmap j)
  have regω (j : ι) : ContDiffOn ℝ 2 (ω j) (D j) :=
    (hs j).2.2.1.log (fun p hp => ((hs j).2.2.2.2.2.1 p hp).ne')
  have reverseJet {F : ι → ℝ × ℝ → ℝ} {q : ℕ}
      (hF : ∀ j, ContDiffOn ℝ q (F j) (D j))
      (hl : UniformJetLimit q T (fun k => F (i k) ∘ τ (i k)) (F i₀ ∘ τ i₀)) :
      UniformJetLimit q Q (fun k => F (i k) ∘ shift (i k)) (F i₀ ∘ shift i₀) := by
    simp only [← hcomp, ← Function.comp_assoc]
    apply (bnc0906_translated_jet_limit_iff hu hT (fun _ => hT) hreflect
      (fun _ => hreflect) (fun k => reg hF (i k)) (reg hF i₀)).2
    intro w hw
    exact (((bnc0906_uniformJetLimit_iff_words.mp hl) w hw).comp reflect).mono hreflect
  have edge {F : ι → ℝ × ℝ → ℝ} {S E : Set (ℝ × ℝ)} (hS : S ⊆ Q)
      (hE : MapsTo reflect S E) (w : List Bool)
      (hF : ∀ j, ContDiffOn ℝ w.length (F j) (D j))
      (hl : TendstoUniformlyOn (fun k => wordPartial T w (F (i k) ∘ τ (i k)))
        (wordPartial T w (F i₀ ∘ τ i₀)) atTop E) :
      TendstoUniformlyOn (fun k => wordPartial Q w (F (i k) ∘ shift (i k)))
        (wordPartial Q w (F i₀ ∘ shift i₀)) atTop S := by
    simp only [← hcomp, ← Function.comp_assoc]
    rw [Metric.tendstoUniformlyOn_iff] at hl ⊢
    intro ε hε
    filter_upwards [hl ε hε] with k hk p hp
    rw [bnc0906_translated_words hu hT hreflect w (reg hF (i k)) (hS hp),
      bnc0906_translated_words hu hT hreflect w (reg hF i₀) (hS hp),
      Real.dist_eq,← mul_sub,abs_mul]
    simpa [Real.dist_eq] using hk _ (hE hp)
  have hleft : MapsTo reflect {p ∈ Q | p.2 = 0} L := by
    intro p hp
    exact ⟨(hreflect hp.1).1,by simp [reflect,bnc0906Translate,hp.2]⟩
  have hright : MapsTo reflect {p ∈ Q | p.1 = 0} R := by
    intro p hp
    exact ⟨by simp [reflect,bnc0906Translate,hp.2],(hreflect hp.1).2⟩
  apply bnc0906_quadrant_upgrade_from_second_edge_limits hη hm hsmall hfixed hgeo
    (reverseJet (fun j => (hs j).2.2.2.1.of_le (by norm_num)) lr)
    (reverseJet (fun j => (regω j).of_le (by norm_num)) lω)
    (reverseJet (fun j => (hs j).2.2.2.2.1.of_le (by norm_num)) lφ)
  · intro w hw
    exact edge (fun _ hp => hp.1) hleft w
      (fun j => (hs j).2.2.2.2.1.of_le (by exact_mod_cast hw)) (hL w hw).2.2
  · intro w hw
    exact edge (fun _ hp => hp.1) hleft w
      (fun j => (regω j).of_le (by exact_mod_cast hw)) (hL w hw).2.1
  · exact edge (fun _ hp => hp.1) hright [false,false]
      (fun j => (hs j).2.2.2.2.1) (hR 2 le_rfl).2.2
  · exact edge (fun _ hp => hp.1) hright [false,false] regω (hR 2 le_rfl).2.1

end CriticalCollapse.BnChainD
