module

public import CriticalCollapse.Proofs.Bnc04b.Commutation
public import CriticalCollapse.Proofs.Bnc04b.PowerTransport

@[expose] public section

namespace CriticalCollapse.Bnc04c

open Set Filter Topology Ode4 Bnc04b

/-- Graph node BNC09-04: restriction of a first
within-domain directional jet to a full dimensional subdomain. -/
theorem bnc0904_first_subset {S D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hsub : S ⊆ D) (hS : UniqueDiffOn ℝ S) (hf : DifferentiableOn ℝ f D)
    (e : ℝ × ℝ) : EqOn (jetPartial S e f) (jetPartial D e f) S := by
  intro p hp
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L e)
    (fderivWithin_subset hsub (hS p hp) (hf p (hsub hp)))

/-- Graph node BNC09-04: restriction preserves all
second directional jets of a C2 field, including boundary points. -/
theorem bnc0904_second_subset {S D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hsub : S ⊆ D) (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 2 f D) (e d : ℝ × ℝ) :
    EqOn (jetPartial S e (jetPartial S d f))
      (jetPartial D e (jetPartial D d f)) S := by
  have hfirst := bnc0904_first_subset hsub hS (hf.differentiableOn (by norm_num)) d
  have hd := (contDiffOn_jetPartial (n := 1) hf hD d).differentiableOn (by norm_num)
  intro p hp
  exact (jetPartial_congr hfirst hp e).trans (bnc0904_first_subset hsub hS hd e hp)

/-- Graph node BNC09-04: restriction preserves the
actual C3 directional jets; no global C3 assumption is needed. -/
theorem bnc0904_third_subset {S D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hsub : S ⊆ D) (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 3 f D) (e d a : ℝ × ℝ) :
    EqOn (jetPartial S e (jetPartial S d (jetPartial S a f)))
      (jetPartial D e (jetPartial D d (jetPartial D a f))) S := by
  have hfirst := bnc0904_first_subset hsub hS (hf.differentiableOn (by norm_num)) a
  have ha := contDiffOn_jetPartial (n := 2) hf hD a
  intro p hp
  exact (jetPartial_congr (fun q hq => jetPartial_congr hfirst hq d) hp e).trans
    (bnc0904_second_subset hsub hS hD ha e d hp)

/-- The canonical order-three jets in the ordering (T2,T3,T1,T0),
. These use the frozen within-domain partials on D. -/
noncomputable def transportJets (D : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (partialV D (partialU D (partialV D φ)),
   partialV D (partialV D (partialV D φ)),
   partialU D (partialU D (partialV D φ)),
   partialU D (partialU D (partialU D φ)))

/-- Graph node BNC09-04: each canonical transport
jet restricts unchanged to any full dimensional rectangle in the punctured domain. -/
theorem bnc0904_transportJets_subset {S D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hsub : S ⊆ D) (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hφ : ContDiffOn ℝ 3 φ D) :
    EqOn (transportJets S φ).1 (transportJets D φ).1 S ∧
    EqOn (transportJets S φ).2.1 (transportJets D φ).2.1 S ∧
    EqOn (transportJets S φ).2.2.1 (transportJets D φ).2.2.1 S ∧
    EqOn (transportJets S φ).2.2.2 (transportJets D φ).2.2.2 S := by
  exact ⟨bnc0904_third_subset hsub hS hD hφ (0,1) (1,0) (0,1),
    bnc0904_third_subset hsub hS hD hφ (0,1) (0,1) (0,1),
    bnc0904_third_subset hsub hS hD hφ (1,0) (1,0) (0,1),
    bnc0904_third_subset hsub hS hD hφ (1,0) (1,0) (1,0)⟩

/-- Graph node BNC09-04: the three actual lower
order sources restrict unchanged along with the canonical jets. -/
theorem bnc0904_sources_subset {S D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hsub : S ⊆ D) (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D) :
    EqOn (thirdSource02 S r φ) (thirdSource02 D r φ) S ∧
    EqOn (thirdSource11 S r φ) (thirdSource11 D r φ) S ∧
    EqOn (thirdSource20 S r φ) (thirdSource20 D r φ) S := by
  have h1φ := bnc0904_first_subset hsub hS (hφ.differentiableOn (by norm_num))
  have h2r := bnc0904_second_subset hsub hS hD (hr.of_le (by norm_num))
  have h2φ := bnc0904_second_subset hsub hS hD (hφ.of_le (by norm_num))
  have h3r := bnc0904_third_subset hsub hS hD hr
  simp only [EqOn] at h1φ h2r h2φ h3r
  have hU (E : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
      partialU E f = jetPartial E (1,0) f := rfl
  have hV (E : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
      partialV E f = jetPartial E (0,1) f := rfl
  refine ⟨?_,?_,?_⟩ <;> intro p hp <;>
    simp only [thirdSource02, thirdSource11, thirdSource20, hU, hV] <;>
    simp only [h3r, h2r, h2φ, h1φ, hp]

/-- Graph node BNC09-04: all four rectangle slice
transports expressed in jets and sources of the original domain D.
The rectangle is a localization device, not a new source regularity premise. -/
theorem bnc0904_transport_on_patch {I J : Set ℝ} {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hD : UniqueDiffOn ℝ D) (hsub : I ×ˢ J ⊆ D)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    let U := partialU D
    let V := partialV D
    let M := U (V φ)
    let T2 := V M
    let T3 := V (V (V φ))
    let T1 := U M
    let T0 := U (U (U φ))
    HasDerivWithinAt (fun v => T2 (p.1,v))
      ((-U r p*T3 p - 5*V r p*T2 p + thirdSource02 D r φ p)/(2*r p)) J p.2 ∧
    HasDerivWithinAt (fun u => T3 (u,p.2))
      ((-U r p*T3 p - 5*V r p*T2 p + thirdSource02 D r φ p)/(2*r p)) I p.1 ∧
    HasDerivWithinAt (fun v => T1 (p.1,v))
      ((-3*U r p*T2 p - 3*V r p*T1 p + thirdSource11 D r φ p)/(2*r p)) J p.2 ∧
    HasDerivWithinAt (fun v => T0 (p.1,v))
      ((-5*U r p*T1 p - V r p*T0 p + thirdSource20 D r φ p)/(2*r p)) J p.2 := by
  let S := I ×ˢ J
  have hS := (Ode4.bn08_rectangle_calculus hI hJ hIn hJn).1
  have eU : EqOn (partialU S r) (partialU D r) S :=
    bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num)) (1,0)
  have eV : EqOn (partialV S r) (partialV D r) S :=
    bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num)) (0,1)
  have eM : EqOn (partialU S (partialV S φ)) (partialU D (partialV D φ)) S :=
    bnc0904_second_subset hsub hS hD (hφ.of_le (by norm_num)) (1,0) (0,1)
  have eP : EqOn (partialU S φ) (partialU D φ) S :=
    bnc0904_first_subset hsub hS (hφ.differentiableOn (by norm_num)) (1,0)
  have eQ : EqOn (partialV S φ) (partialV D φ) S :=
    bnc0904_first_subset hsub hS (hφ.differentiableOn (by norm_num)) (0,1)
  have hw : ∀ q ∈ S, 2*r q*partialU S (partialV S φ) q +
      partialU S r q*partialV S φ q + partialV S r q*partialU S φ q = 0 := by
    intro q hq
    rw [eM hq, eU hq, eV hq, eP hq, eQ hq]
    exact hWave q (hsub hq)
  obtain ⟨e2,e3,e1,e0⟩ := bnc0904_transportJets_subset hsub hS hD hφ
  obtain ⟨s02,s11,s20⟩ := bnc0904_sources_subset hsub hS hD hr hφ
  obtain ⟨t2,t3,t1,t0⟩ := bnc0904_transport_derivatives hI hJ hIn hJn
    (hr.mono hsub) (hφ.mono hsub) (fun q hq => hrpos q (hsub hq)) hw hp
  change EqOn (partialV S (partialU S (partialV S φ))) _ S at e2
  change EqOn (partialV S (partialV S (partialV S φ))) _ S at e3
  change EqOn (partialU S (partialU S (partialV S φ))) _ S at e1
  change EqOn (partialU S (partialU S (partialU S φ))) _ S at e0
  dsimp only at t2 t3 t1 t0 ⊢
  rw [eU hp,eV hp,e2 hp,e3 hp,s02 hp] at t2 t3
  rw [eU hp,eV hp,e2 hp,e1 hp,s11 hp] at t1
  rw [eU hp,eV hp,e1 hp,e0 hp,s20 hp] at t0
  exact ⟨t2.congr_of_mem (fun v hv => (e2 (x := (p.1,v)) ⟨hp.1,hv⟩).symm) hp.2,
    t3.congr_of_mem (fun u hu => (e3 (x := (u,p.2)) ⟨hu,hp.2⟩).symm) hp.1,
    t1.congr_of_mem (fun v hv => (e1 (x := (p.1,v)) ⟨hp.1,hv⟩).symm) hp.2,
    t0.congr_of_mem (fun v hv => (e0 (x := (p.1,v)) ⟨hp.1,hv⟩).symm) hp.2⟩

/-- The four source differential transports at a point, with the canonical
jets of D and the indicated one-dimensional slice domains;. -/
def TransportAt (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (I J : Set ℝ) (p : ℝ × ℝ) : Prop :=
  let U := partialU D
  let V := partialV D
  let M := U (V φ)
  let T2 := V M
  let T3 := V (V (V φ))
  let T1 := U M
  let T0 := U (U (U φ))
  HasDerivWithinAt (fun v => T2 (p.1,v))
    ((-U r p*T3 p - 5*V r p*T2 p + thirdSource02 D r φ p)/(2*r p)) J p.2 ∧
  HasDerivWithinAt (fun u => T3 (u,p.2))
    ((-U r p*T3 p - 5*V r p*T2 p + thirdSource02 D r φ p)/(2*r p)) I p.1 ∧
  HasDerivWithinAt (fun v => T1 (p.1,v))
    ((-3*U r p*T2 p - 3*V r p*T1 p + thirdSource11 D r φ p)/(2*r p)) J p.2 ∧
  HasDerivWithinAt (fun v => T0 (p.1,v))
    ((-5*U r p*T1 p - V r p*T0 p + thirdSource20 D r φ p)/(2*r p)) J p.2

/-- Graph node BNC09-04: two nondegenerate
rectangles cover the punctured quadrant, including each punctured axis. -/
theorem bnc0904_punctured_patches {uEdge η : ℝ} (hη : 0 < η) :
    (Ico (uEdge-η) uEdge ×ˢ Icc uEdge (uEdge+η) ⊆ bncPuncturedQuadrant uEdge η) ∧
    (Icc (uEdge-η) uEdge ×ˢ Ioc uEdge (uEdge+η) ⊆ bncPuncturedQuadrant uEdge η) ∧
    (Ico (uEdge-η) uEdge).Nontrivial ∧ (Ioc uEdge (uEdge+η)).Nontrivial ∧
    (Icc (uEdge-η) uEdge).Nontrivial ∧ (Icc uEdge (uEdge+η)).Nontrivial := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    refine ⟨⟨⟨hp.1.1,hp.1.2.le⟩,hp.2⟩,?_⟩
    simp only [mem_singleton_iff]
    intro he
    have hx := congrArg Prod.fst he
    linarith [hp.1.2]
  · intro p hp
    refine ⟨⟨hp.1,⟨hp.2.1.le,hp.2.2⟩⟩,?_⟩
    simp only [mem_singleton_iff]
    intro he
    have hy := congrArg Prod.snd he
    linarith [hp.2.1]
  · exact ⟨uEdge-η,⟨le_rfl,by linarith⟩,uEdge-η/2,
      ⟨by linarith,by linarith⟩,by linarith⟩
  · exact ⟨uEdge+η/2,⟨by linarith,by linarith⟩,uEdge+η,
      ⟨by linarith,le_rfl⟩,by linarith⟩
  · exact ⟨uEdge-η,⟨le_rfl,by linarith⟩,uEdge,
      ⟨by linarith,le_rfl⟩,by linarith⟩
  · exact ⟨uEdge,⟨le_rfl,by linarith⟩,uEdge+η,
      ⟨by linarith,le_rfl⟩,by linarith⟩

/-- Graph node BNC09-04: canonical punctured-quadrant
transport derivatives on both covering rectangles, including their one-sided
axis derivatives. These are actual domain jets, with no C4 premise. -/
theorem bnc0904_transport_punctured {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (bncPuncturedQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 3 φ (bncPuncturedQuadrant uEdge η))
    (hrpos : ∀ p ∈ bncPuncturedQuadrant uEdge η, 0 < r p)
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0) :
    (∀ p ∈ bncPuncturedQuadrant uEdge η, p.1 < uEdge →
      TransportAt (bncPuncturedQuadrant uEdge η) r φ
        (Ico (uEdge-η) uEdge) (Icc uEdge (uEdge+η)) p) ∧
    (∀ p ∈ bncPuncturedQuadrant uEdge η, uEdge < p.2 →
      TransportAt (bncPuncturedQuadrant uEdge η) r φ
        (Icc (uEdge-η) uEdge) (Ioc uEdge (uEdge+η)) p) := by
  obtain ⟨hleft,htop,hIn,hJn,hIc,hJc⟩ := bnc0904_punctured_patches (uEdge := uEdge) hη
  have hD := (bnc0904_punctured_calculus uEdge hη).1
  constructor
  · intro p hp hu
    exact bnc0904_transport_on_patch ordConnected_Ico ordConnected_Icc hIn hJc hD
      hleft hr hφ hrpos hWave ⟨⟨hp.1.1.1,hu⟩,hp.1.2⟩
  · intro p hp hv
    exact bnc0904_transport_on_patch ordConnected_Icc ordConnected_Ioc hIc hJn hD
      htop hr hφ hrpos hWave ⟨hp.1.1,⟨hv,hp.1.2.2⟩⟩

/-- Graph node BNC09-04: the actual three source
terms are continuous on the punctured C3 domain. No boundedness at c is inferred. -/
theorem bnc0904_sources_continuous {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D) :
    ContinuousOn (thirdSource02 D r φ) D ∧
    ContinuousOn (thirdSource11 D r φ) D ∧
    ContinuousOn (thirdSource20 D r φ) D := by
  have c1 {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (e : ℝ × ℝ) :=
    (contDiffOn_jetPartial (n := 2) hf hD e).continuousOn
  have c2 {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (e d : ℝ × ℝ) :=
    (contDiffOn_jetPartial (n := 1) (contDiffOn_jetPartial (n := 2) hf hD d) hD e).continuousOn
  have c3 {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (e d a : ℝ × ℝ) :=
    (contDiffOn_jetPartial (n := 0) (contDiffOn_jetPartial (n := 1)
      (contDiffOn_jetPartial (n := 2) hf hD a) hD d) hD e).continuousOn
  refine ⟨?_,?_,?_⟩
  · exact (((((c2 hr (1,0) (0,1)).const_mul (-2)).mul (c2 hφ (0,1) (0,1))).sub
      (((c2 hr (0,1) (0,1)).const_mul 4).mul (c2 hφ (1,0) (0,1)))).sub
      ((c3 hr (1,0) (0,1) (0,1)).mul (c1 hφ (0,1)))).sub
      ((c3 hr (0,1) (0,1) (0,1)).mul (c1 hφ (1,0)))
  · exact ((((((c2 hr (1,0) (0,1)).const_mul (-4)).mul (c2 hφ (1,0) (0,1))).sub
      ((c2 hr (1,0) (1,0)).mul (c2 hφ (0,1) (0,1)))).sub
      ((c2 hr (0,1) (0,1)).mul (c2 hφ (1,0) (1,0)))).sub
      ((c3 hr (1,0) (1,0) (0,1)).mul (c1 hφ (0,1)))).sub
      ((c3 hr (1,0) (0,1) (0,1)).mul (c1 hφ (1,0)))
  · exact (((((c2 hr (1,0) (1,0)).const_mul (-4)).mul (c2 hφ (1,0) (0,1))).sub
      (((c2 hr (1,0) (0,1)).const_mul 2).mul (c2 hφ (1,0) (1,0)))).sub
      ((c3 hr (1,0) (1,0) (1,0)).mul (c1 hφ (0,1)))).sub
      ((c3 hr (1,0) (1,0) (0,1)).mul (c1 hφ (1,0)))

/-- Graph node BNC09-04: all canonical third jets
are continuous within their domain under exactly the source C3 regularity. -/
theorem bnc0904_transportJets_continuous {D : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hφ : ContDiffOn ℝ 3 φ D) :
    ContinuousOn (transportJets D φ).1 D ∧
    ContinuousOn (transportJets D φ).2.1 D ∧
    ContinuousOn (transportJets D φ).2.2.1 D ∧
    ContinuousOn (transportJets D φ).2.2.2 D := by
  have c (e d a : ℝ × ℝ) :=
    (contDiffOn_jetPartial (n := 0) (contDiffOn_jetPartial (n := 1)
      (contDiffOn_jetPartial (n := 2) hφ hD a) hD d) hD e).continuousOn
  exact ⟨c (0,1) (1,0) (0,1),c (0,1) (0,1) (0,1),
    c (1,0) (1,0) (0,1),c (1,0) (1,0) (1,0)⟩

/-- Graph node BNC09-04: the four characteristic
integral identities for the ORIGINAL canonical jets on every positive-radius
closed rectangle contained in the domain. The horizontal formula is in u
orientation; reversing it gives the source's x orientation. This includes
punctured-axis segments that stay away from c, with all endpoint derivatives
one-sided. No jet/source bound or C4 premise is added. -/
theorem bnc0904_integrals_on_patch {a b c d : ℝ} {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ} (hab : a < b) (hcd : c < d)
    (hD : UniqueDiffOn ℝ D) (hsub : Icc a b ×ˢ Icc c d ⊆ D)
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0) :
    let U := partialU D
    let V := partialV D
    let T2 := (transportJets D φ).1
    let T3 := (transportJets D φ).2.1
    let T1 := (transportJets D φ).2.2.1
    let T0 := (transportJets D φ).2.2.2
    (∀ u ∈ Icc a b,
      (r (u,d))^(5/2:ℝ)*T2 (u,d) = (r (u,c))^(5/2:ℝ)*T2 (u,c) +
        ∫ v in c..d, (r (u,v))^(3/2:ℝ)*
          (-U r (u,v)*T3 (u,v)+thirdSource02 D r φ (u,v))/2) ∧
    (∀ v ∈ Icc c d,
      (r (b,v))^(1/2:ℝ)*T3 (b,v) = (r (a,v))^(1/2:ℝ)*T3 (a,v) +
        ∫ u in a..b, (r (u,v))^(-(1/2):ℝ)*
          (-5*V r (u,v)*T2 (u,v)+thirdSource02 D r φ (u,v))/2) ∧
    (∀ u ∈ Icc a b,
      (r (u,d))^(3/2:ℝ)*T1 (u,d) = (r (u,c))^(3/2:ℝ)*T1 (u,c) +
        ∫ v in c..d, (r (u,v))^(1/2:ℝ)*
          (-3*U r (u,v)*T2 (u,v)+thirdSource11 D r φ (u,v))/2) ∧
    (∀ u ∈ Icc a b,
      (r (u,d))^(1/2:ℝ)*T0 (u,d) = (r (u,c))^(1/2:ℝ)*T0 (u,c) +
        ∫ v in c..d, (r (u,v))^(-(1/2):ℝ)*
          (-5*U r (u,v)*T1 (u,v)+thirdSource20 D r φ (u,v))/2) := by
  let S := Icc a b ×ˢ Icc c d
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc c d).Nontrivial := ⟨c,⟨le_rfl,hcd.le⟩,d,⟨hcd.le,le_rfl⟩,hcd.ne⟩
  have hS := (Ode4.bn08_rectangle_calculus ordConnected_Icc ordConnected_Icc hIn hJn).1
  have eU : EqOn (partialU S r) (partialU D r) S :=
    bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num)) (1,0)
  have eV : EqOn (partialV S r) (partialV D r) S :=
    bnc0904_first_subset hsub hS (hr.differentiableOn (by norm_num)) (0,1)
  have drU (p : ℝ × ℝ) (hp : p ∈ S) :
      HasDerivWithinAt (fun u => r (u,p.2)) (partialU D r p) (Icc a b) p.1 := by
    rw [← eU hp]
    exact Calc.hasDerivWithinAt_slice_partialU hp.2
      ((hr.mono hsub).differentiableOn (by norm_num) p hp)
  have drV (p : ℝ × ℝ) (hp : p ∈ S) :
      HasDerivWithinAt (fun v => r (p.1,v)) (partialV D r p) (Icc c d) p.2 := by
    rw [← eV hp]
    exact Calc.hasDerivWithinAt_slice_partialV hp.1
      ((hr.mono hsub).differentiableOn (by norm_num) p hp)
  have tr (p : ℝ × ℝ) (hp : p ∈ S) : TransportAt D r φ (Icc a b) (Icc c d) p :=
    bnc0904_transport_on_patch ordConnected_Icc ordConnected_Icc hIn hJn hD hsub hr hφ hrpos hWave hp
  obtain ⟨c2,c3,c1,_c0⟩ := bnc0904_transportJets_continuous hD hφ
  obtain ⟨s02,s11,s20⟩ := bnc0904_sources_continuous hD hr hφ
  have cUr := (DoubleNull.contDiffOn_partialU (n := 2) hr hD).continuousOn
  have cVr := (DoubleNull.contDiffOn_partialV (n := 2) hr hD).continuousOn
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    have hF : ContinuousOn (fun v => -partialU D r (u,v)*(transportJets D φ).2.1 (u,v)+thirdSource02 D r φ (u,v)) (Icc c d) :=
      ((cUr.neg.mul c3).add s02).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => hsub ⟨hu,hv⟩)
    have result := bnc0904_weighted_transport (a := (5/2:ℝ))
      (r := fun v => r (u,v)) (T := fun v => (transportJets D φ).1 (u,v)) hcd.le hF
      (fun v hv => hrpos (u,v) (hsub ⟨hu,hv⟩))
      (fun v hv => drV (u,v) ⟨hu,hv⟩)
      (fun v hv => (tr (u,v) ⟨hu,hv⟩).1) (by
        intro v hv
        have hrn : r (u,v) ≠ 0 := (hrpos (u,v) (hsub ⟨hu,hv⟩)).ne'
        dsimp only [TransportAt, transportJets]
        field_simp [hrn]
        ring)
    simpa only [show (5/2:ℝ)-1 = 3/2 by norm_num] using result
  · intro v hv
    have hF : ContinuousOn (fun u => -5*partialV D r (u,v)*(transportJets D φ).1 (u,v)+thirdSource02 D r φ (u,v)) (Icc a b) :=
      (((cVr.const_mul (-5)).mul c2).add s02).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun u hu => hsub ⟨hu,hv⟩)
    have result := bnc0904_weighted_transport (a := (1/2:ℝ))
      (r := fun u => r (u,v)) (T := fun u => (transportJets D φ).2.1 (u,v)) hab.le hF
      (fun u hu => hrpos (u,v) (hsub ⟨hu,hv⟩))
      (fun u hu => drU (u,v) ⟨hu,hv⟩)
      (fun u hu => (tr (u,v) ⟨hu,hv⟩).2.1) (by
        intro u hu
        have hrn : r (u,v) ≠ 0 := (hrpos (u,v) (hsub ⟨hu,hv⟩)).ne'
        dsimp only [TransportAt, transportJets]
        field_simp [hrn]
        ring)
    simpa only [show (1/2:ℝ)-1 = -(1/2) by norm_num] using result
  · intro u hu
    have hF : ContinuousOn (fun v => -3*partialU D r (u,v)*(transportJets D φ).1 (u,v)+thirdSource11 D r φ (u,v)) (Icc c d) :=
      (((cUr.const_mul (-3)).mul c2).add s11).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => hsub ⟨hu,hv⟩)
    have result := bnc0904_weighted_transport (a := (3/2:ℝ))
      (r := fun v => r (u,v)) (T := fun v => (transportJets D φ).2.2.1 (u,v)) hcd.le hF
      (fun v hv => hrpos (u,v) (hsub ⟨hu,hv⟩))
      (fun v hv => drV (u,v) ⟨hu,hv⟩)
      (fun v hv => (tr (u,v) ⟨hu,hv⟩).2.2.1) (by
        intro v hv
        have hrn : r (u,v) ≠ 0 := (hrpos (u,v) (hsub ⟨hu,hv⟩)).ne'
        dsimp only [TransportAt, transportJets]
        field_simp [hrn]
        ring)
    simpa only [show (3/2:ℝ)-1 = 1/2 by norm_num] using result
  · intro u hu
    have hF : ContinuousOn (fun v => -5*partialU D r (u,v)*(transportJets D φ).2.2.1 (u,v)+thirdSource20 D r φ (u,v)) (Icc c d) :=
      (((cUr.const_mul (-5)).mul c1).add s20).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun v hv => hsub ⟨hu,hv⟩)
    have result := bnc0904_weighted_transport (a := (1/2:ℝ))
      (r := fun v => r (u,v)) (T := fun v => (transportJets D φ).2.2.2 (u,v)) hcd.le hF
      (fun v hv => hrpos (u,v) (hsub ⟨hu,hv⟩))
      (fun v hv => drV (u,v) ⟨hu,hv⟩)
      (fun v hv => (tr (u,v) ⟨hu,hv⟩).2.2.2) (by
        intro v hv
        have hrn : r (u,v) ≠ 0 := (hrpos (u,v) (hsub ⟨hu,hv⟩)).ne'
        dsimp only [TransportAt, transportJets]
        field_simp [hrn]
        ring)
    simpa only [show (1/2:ℝ)-1 = -(1/2) by norm_num] using result

/-- Graph node BNC09-04: the transported
mixed jet V(U(V phi)) equals the source's canonical U(V(V phi)). -/
theorem bnc0904_transportJets_canonical {D : Set (ℝ × ℝ)} {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hr : ContDiffOn ℝ 3 r D) (hφ : ContDiffOn ℝ 3 φ D)
    (hrpos : ∀ p ∈ D, 0 < r p)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p +
      partialU D r p*partialV D φ p + partialV D r p*partialU D φ p = 0) :
    EqOn (transportJets D φ).1 (partialU D (partialV D (partialV D φ))) D :=
  (bnc0904_mixed_third_regular hD hcl hr hφ hrpos hWave).1.symm

/-- The four characteristic integral identities of
in original (u,v) coordinates. The second integral is oriented from u to
the E2 edge, equivalently from x=0 to x=uEdge-u. -/
def CharacteristicIdentities (D : Set (ℝ × ℝ)) (r φ : ℝ × ℝ → ℝ)
    (uEdge : ℝ) (p : ℝ × ℝ) : Prop :=
  let U := partialU D
  let V := partialV D
  let T2 := (transportJets D φ).1
  let T3 := (transportJets D φ).2.1
  let T1 := (transportJets D φ).2.2.1
  let T0 := (transportJets D φ).2.2.2
  ((r p)^(5/2:ℝ)*T2 p = (r (p.1,uEdge))^(5/2:ℝ)*T2 (p.1,uEdge) +
      ∫ v in uEdge..p.2, (r (p.1,v))^(3/2:ℝ)*
        (-U r (p.1,v)*T3 (p.1,v)+thirdSource02 D r φ (p.1,v))/2) ∧
  ((r p)^(1/2:ℝ)*T3 p = (r (uEdge,p.2))^(1/2:ℝ)*T3 (uEdge,p.2) +
      ∫ u in p.1..uEdge, (r (u,p.2))^(-(1/2):ℝ)*
        (5*V r (u,p.2)*T2 (u,p.2)-thirdSource02 D r φ (u,p.2))/2) ∧
  ((r p)^(3/2:ℝ)*T1 p = (r (p.1,uEdge))^(3/2:ℝ)*T1 (p.1,uEdge) +
      ∫ v in uEdge..p.2, (r (p.1,v))^(1/2:ℝ)*
        (-3*U r (p.1,v)*T2 (p.1,v)+thirdSource11 D r φ (p.1,v))/2) ∧
  ((r p)^(1/2:ℝ)*T0 p = (r (p.1,uEdge))^(1/2:ℝ)*T0 (p.1,uEdge) +
      ∫ v in uEdge..p.2, (r (p.1,v))^(-(1/2):ℝ)*
        (-5*U r (p.1,v)*T1 (p.1,v)+thirdSource20 D r φ (p.1,v))/2)

/-- Graph node BNC09-04: the four source integral
identities assembled at each point strictly between the two axes. All
edge terms are the ORIGINAL punctured-domain jets, and all integrals
start on the source E1/E2 edges. The excluded axis-to-corner limits do not
follow from punctured C3; PunctureAudit gives an exact counterexample. -/
theorem bnc0904_characteristic_interior {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (bncPuncturedQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 3 φ (bncPuncturedQuadrant uEdge η))
    (hrpos : ∀ p ∈ bncPuncturedQuadrant uEdge η, 0 < r p)
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0)
    {p : ℝ × ℝ} (hp : p ∈ bncPuncturedQuadrant uEdge η)
    (hu : p.1 < uEdge) (hv : uEdge < p.2) :
    CharacteristicIdentities (bncPuncturedQuadrant uEdge η) r φ uEdge p := by
  let D := bncPuncturedQuadrant uEdge η
  have hD := (bnc0904_punctured_calculus uEdge hη).1
  have hV : Icc (uEdge-η) ((p.1+uEdge)/2) ×ˢ Icc uEdge p.2 ⊆ D := by
    intro q hq
    refine ⟨⟨⟨hq.1.1,by linarith [hq.1.2]⟩,⟨hq.2.1,hq.2.2.trans hp.1.2.2⟩⟩,?_⟩
    simp only [mem_singleton_iff]
    intro he
    have he1 := congrArg Prod.fst he
    linarith [hq.1.2]
  have hH : Icc p.1 uEdge ×ˢ Icc ((uEdge+p.2)/2) (uEdge+η) ⊆ D := by
    intro q hq
    refine ⟨⟨⟨hp.1.1.1.trans hq.1.1,hq.1.2⟩,⟨by linarith [hq.2.1],hq.2.2⟩⟩,?_⟩
    simp only [mem_singleton_iff]
    intro he
    have he2 := congrArg Prod.snd he
    linarith [hq.2.1]
  have vrows := bnc0904_integrals_on_patch
    (show uEdge-η < (p.1+uEdge)/2 by linarith [hp.1.1.1]) hv
    hD hV hr hφ hrpos hWave
  have hrow := (bnc0904_integrals_on_patch hu
    (show (uEdge+p.2)/2 < uEdge+η by linarith [hp.1.2.2])
    hD hH hr hφ hrpos hWave).2.1 p.2 ⟨by linarith,hp.1.2.2⟩
  have hpV : p.1 ∈ Icc (uEdge-η) ((p.1+uEdge)/2) := ⟨hp.1.1.1,by linarith⟩
  dsimp only [CharacteristicIdentities]
  refine ⟨vrows.1 p.1 hpV,?_,vrows.2.2.1 p.1 hpV,vrows.2.2.2 p.1 hpV⟩
  have hneg :
      (∫ u in p.1..uEdge, (r (u,p.2))^(-(1/2):ℝ)*
        (-5*partialV D r (u,p.2)*(transportJets D φ).1 (u,p.2)+thirdSource02 D r φ (u,p.2))/2) =
      -(∫ u in p.1..uEdge, (r (u,p.2))^(-(1/2):ℝ)*
        (5*partialV D r (u,p.2)*(transportJets D φ).1 (u,p.2)-thirdSource02 D r φ (u,p.2))/2) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext u
    ring
  rw [hneg] at hrow
  linarith

end CriticalCollapse.Bnc04c
