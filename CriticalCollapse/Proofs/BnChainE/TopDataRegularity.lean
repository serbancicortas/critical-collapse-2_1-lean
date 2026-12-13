module

public import CriticalCollapse.Proofs.BnChainE.TopData
public import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology DoubleNull

/-- Graph node BND-DATA, affine fibre calculus
. On a closed source interval the
derivative of a fibre restriction is the ambient within derivative
applied to the fibre direction, including at both endpoints. -/
theorem bndData_fibre_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} {f : E → F} {path : ℝ → E} {v : E} {a b : ℝ}
    (hab : a < b) (hf : DifferentiableOn ℝ f D)
    (hpath : ∀ x, HasDerivAt path v x)
    (hm : MapsTo path (Icc a b) D) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (fun z => f (path z)) (Icc a b) x = fderivWithin ℝ f D (path x) v := by
  exact ((hf _ (hm hx)).hasFDerivWithinAt.comp_hasDerivWithinAt x
    (hpath x).hasDerivWithinAt hm).derivWithin (uniqueDiffOn_Icc hab x hx)

/-- Graph node BND-DATA, joint fibre-jet continuity
. An auxiliary independent parameter
and the fixed background domain form a product carrier. C2 on
this carrier supplies continuity of every fibre jet through order
two after continuous evaluation at (epsilon,u_epsilon,zeta).
No derivative in epsilon of the evaluation map is required. -/
theorem bndData_fibre_jets
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set (ℝ × (ℝ × ℝ))} {S : Set (ℝ × ℝ)}
    {G : ℝ × (ℝ × ℝ) → F} {u lo hi : ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hG : ContDiffOn ℝ 2 G D)
    (hu : ContinuousOn u (Prod.fst '' S))
    (hwidth : ∀ ε ∈ Prod.fst '' S, lo ε < hi ε)
    (hmap : ∀ ε ∈ Prod.fst '' S, ∀ ζ ∈ Icc (lo ε) (hi ε), (ε,u ε,ζ) ∈ D)
    (hS : ∀ p ∈ S, p.2 ∈ Icc (lo p.1) (hi p.1)) :
    ∀ j ≤ 2, ContinuousOn
      (fun p : ℝ × ℝ => iteratedDerivWithin j (fun ζ => G (p.1,u p.1,ζ))
        (Icc (lo p.1) (hi p.1)) p.2) S := by
  let v : ℝ × (ℝ × ℝ) := (0,0,1)
  let g₁ := fun p => fderivWithin ℝ G D p v
  let g₂ := fun p => fderivWithin ℝ g₁ D p v
  have hg₁ : ContDiffOn ℝ 1 g₁ D :=
    (hG.fderivWithin hD (by norm_num)).clm_apply contDiffOn_const
  have hg₁d : ContDiffOn ℝ 0 (fderivWithin ℝ g₁ D) D := hg₁.fderivWithin hD (by norm_num)
  have hg₂ : ContinuousOn g₂ D := (hg₁d.clm_apply contDiffOn_const).continuousOn
  have hpath (ε ζ : ℝ) : HasDerivAt (fun z : ℝ => (ε,u ε,z)) v ζ := by
    exact (hasDerivAt_const ζ ε).prodMk ((hasDerivAt_const ζ (u ε)).prodMk (hasDerivAt_id ζ))
  have hjet₁ (ε : ℝ) (hε : ε ∈ Prod.fst '' S) :
      EqOn (derivWithin (fun ζ => G (ε,u ε,ζ)) (Icc (lo ε) (hi ε)))
        (fun ζ => g₁ (ε,u ε,ζ)) (Icc (lo ε) (hi ε)) := by
    intro ζ hζ
    exact bndData_fibre_derivative (hwidth ε hε) (hG.differentiableOn (by norm_num))
      (hpath ε) (hmap ε hε) hζ
  have hjet₂ (ε : ℝ) (hε : ε ∈ Prod.fst '' S) (ζ : ℝ) (hζ : ζ ∈ Icc (lo ε) (hi ε)) :
      iteratedDerivWithin 2 (fun z => G (ε,u ε,z)) (Icc (lo ε) (hi ε)) ζ = g₂ (ε,u ε,ζ) := by
    rw [show (2:ℕ)=1+1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]
    rw [derivWithin_congr (hjet₁ ε hε) (hjet₁ ε hε hζ)]
    exact bndData_fibre_derivative (hwidth ε hε) (hg₁.differentiableOn (by norm_num))
      (hpath ε) (hmap ε hε) hζ
  have hinput : ContinuousOn (fun p : ℝ × ℝ => (p.1,u p.1,p.2)) S :=
    continuousOn_fst.prodMk ((hu.comp continuousOn_fst (fun p hp => mem_image_of_mem _ hp)).prodMk continuousOn_snd)
  have hinputD : MapsTo (fun p : ℝ × ℝ => (p.1,u p.1,p.2)) S D :=
    fun p hp => hmap p.1 (mem_image_of_mem _ hp) p.2 (hS p hp)
  intro j hj
  interval_cases j
  · simpa only [iteratedDerivWithin_zero,Function.comp_def] using hG.continuousOn.comp hinput hinputD
  · apply (hg₁.continuousOn.comp hinput hinputD).congr
    intro p hp
    simpa only [iteratedDerivWithin_one,Function.comp_apply] using
      hjet₁ p.1 (mem_image_of_mem _ hp) (hS p hp)
  · apply (hg₂.comp hinput hinputD).congr
    intro p hp
    exact hjet₂ p.1 (mem_image_of_mem _ hp) p.2 (hS p hp)

/-- Graph node BND-DATA, the actual source top field on the
independent-parameter/background product.
The coefficients are polynomial in epsilon; all background derivatives
are within the frozen background domain. This supplies the previously
assumed joint C2 regularity from background C3 radius and C2 lapse/scalar. -/
theorem bndData_lift_regular
    {Dbg : Set (ℝ × ℝ)} {εa εb : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ Dbg)
    (hΩ : ContDiffOn ℝ 2 Ω Dbg) (hr : ContDiffOn ℝ 3 r Dbg)
    (hφ : ContDiffOn ℝ 2 φ Dbg)
    (hpos : ∀ p ∈ Dbg, 0 < Ω p ∧ 0 < partialV Dbg r p) :
    ContDiffOn ℝ 2 (fun t : ℝ × (ℝ × ℝ) =>
      (r t.2,
        (t.1*(2-t.1)*Real.log 2+(1-t.1)^2*
          (Real.log (Ω t.2)-Real.log (partialV Dbg r t.2))+
            Real.log (partialV Dbg r t.2), (1-t.1)*φ t.2)))
      (Icc εa εb ×ˢ Dbg) := by
  have hm : MapsTo (Prod.snd : ℝ × (ℝ × ℝ) → ℝ × ℝ) (Icc εa εb ×ˢ Dbg) Dbg :=
    fun _ h => h.2
  have hΩ' := (hΩ.log (fun p hp => (hpos p hp).1.ne')).comp contDiffOn_snd hm
  have hv : ContDiffOn ℝ 2 (partialV Dbg r) Dbg := contDiffOn_partialV (n := 2) hr hD
  have hv' := (hv.log (fun p hp => (hpos p hp).2.ne')).comp contDiffOn_snd hm
  have he : ContDiffOn ℝ 2 (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) (Icc εa εb ×ˢ Dbg) := contDiffOn_fst
  exact ((hr.of_le (by norm_num)).comp contDiffOn_snd hm).prodMk
    ((((he.mul (contDiffOn_const.sub he)).mul contDiffOn_const).add
      (((contDiffOn_const.sub he).pow 2).mul (hΩ'.sub hv'))).add hv' |>.prodMk
        ((contDiffOn_const.sub he).mul (hφ.comp contDiffOn_snd hm)))

/-- Graph node BND-DATA, actual top-data convergence from the
background solution. All joint-jet
continuity and fibre regularity premises of the compactness argument
are discharged from the source background regularity and positivity.
The radius needs only C3, and the lapse/scalar only C2 here.
The data are exactly bndTopData, including the logarithmic lapse
correction and the actual shifts u_epsilon-u_epsilon0. -/
theorem bndData_from_background
    {Dbg : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {X : ℝ → ℝ} {εn : ℕ → ℝ} {εa εb ε₀ δ θ : ℝ}
    (hεa : 0 < εa) (hab : εa < εb) (hε₀ : ε₀ ∈ Icc εa εb)
    (hεn : ∀ n, εn n ∈ Icc εa εb) (hlim : Tendsto εn atTop (𝓝 ε₀))
    (hδ : 0 < δ) (hθ : 0 < θ)
    (hI : Elem.uEps ε₀+δ/2 < X ε₀-θ)
    (hX : ContinuousOn X (Icc εa εb))
    (hD : UniqueDiffOn ℝ Dbg)
    (hΩ : ContDiffOn ℝ 2 Ω Dbg) (hr : ContDiffOn ℝ 3 r Dbg)
    (hφ : ContDiffOn ℝ 2 φ Dbg)
    (hpos : ∀ p ∈ Dbg, 0 < Ω p ∧ 0 < partialV Dbg r p)
    (hwidth : ∀ ε ∈ Icc εa εb, Elem.uEps ε < X ε)
    (hmap : ∀ ε ∈ Icc εa εb, ∀ ζ ∈ Icc (Elem.uEps ε) (X ε),
      (Elem.uEps ε,ζ) ∈ Dbg) :
    ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j
        (fun ζ => bndTopData Dbg Ω r φ (εn n) (ζ+(Elem.uEps (εn n)-Elem.uEps ε₀)))
        (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)))
      (iteratedDerivWithin j (bndTopData Dbg Ω r φ ε₀)
        (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)))
      atTop (Icc (Elem.uEps ε₀+δ/2) (X ε₀-θ)) := by
  let J := Icc εa εb
  let S := {p : ℝ × ℝ | p.1 ∈ J ∧ Elem.uEps p.1+δ/4 ≤ p.2 ∧ p.2 ≤ X p.1}
  let F := fun t : ℝ × (ℝ × ℝ) =>
    (r t.2,
      (t.1*(2-t.1)*Real.log 2+(1-t.1)^2*
        (Real.log (Ω t.2)-Real.log (partialV Dbg r t.2))+
          Real.log (partialV Dbg r t.2), (1-t.1)*φ t.2))
  have hF : ContDiffOn ℝ 2 F (J ×ˢ Dbg) := bndData_lift_regular hD hΩ hr hφ hpos
  have hproj : Prod.fst '' S ⊆ J := by
    rintro ε ⟨p,hp,rfl⟩
    exact hp.1
  have hu : ContinuousOn Elem.uEps (Prod.fst '' S) :=
    Elem.bn01_continuousOn.mono (fun ε hε => hεa.trans_le (hproj hε).1)
  have hjets := bndData_fibre_jets ((uniqueDiffOn_Icc hab).prod hD) hF hu
    (fun ε hε => hwidth ε (hproj hε))
    (fun ε hε ζ hζ => ⟨hproj hε,hmap ε (hproj hε) ζ hζ⟩)
    (fun p hp => show p.2 ∈ Icc (Elem.uEps p.1) (X p.1) from
      ⟨by linarith [hp.2.1],hp.2.2⟩)
  apply bndData_uniform_jets hεa hε₀ hεn hlim hδ hθ hI hX
  · intro ε hε
    change ContDiffOn ℝ 2 (fun ζ => F (ε,Elem.uEps ε,ζ)) (Icc (Elem.uEps ε) (X ε))
    exact hF.comp (contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id))
      (fun ζ hζ => ⟨hε,hmap ε hε ζ hζ⟩)
  · exact hjets

end CriticalCollapse.BnChainE
