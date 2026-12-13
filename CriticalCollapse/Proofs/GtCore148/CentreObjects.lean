module

public import CriticalCollapse.Proofs.GtCt14e.Main
public import CriticalCollapse.Proofs.Gt13.Representation
public import CriticalCollapse.Proofs.SmallSet2.CtxRepr

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set Loc4 GtCt14 SmallSet2.Unique

/--: Sigma(F), the unique centre-data solution.
On the GT-CT-14 existence domain this chooses that solution. For the converse
at L.533, the same choice is defined whenever any classical solution with
centre trace F exists; uniqueness identifies the two choices on the triangle.
Outside that domain the zero triple is only a total-function default. -/
noncomputable def centreSigma (Λ δ : ℝ) (F : ℝ → ℝ) : Triple := by
  classical
  exact if h : ∃ X : Triple, X ∈ classUJ Λ F 0 δ then Classical.choose h else 0

/--: the radius along the initial cone,
written in (rho,t) coordinates, where u=0 means rho=t=v/2. -/
noncomputable def centreConeRadius (X : Triple) (v : ℝ) : ℝ := X.1 (v/2,v/2)

/--: K(F), the cone trace of the S[N] part,
here expressed for its source solution triple X=Sigma(F). -/
noncomputable def centreCorrection (δ : ℝ) (X : Triple) (v : ℝ) : ℝ :=
  Abel.sideS (scalarSource 0 δ X) (v/2,v/2)

/--: the source map Theta, using the landed
within-interval Abel inverse. The inverse's C1 domain is not built into this
total-function definition; it must be proved for any use of its right inverse. -/
noncomputable def centreTheta (Λ δ : ℝ) (φd F : ℝ → ℝ) : ℝ → ℝ :=
  Abel.abelInverse δ (fun v => φd (centreConeRadius (centreSigma Λ δ F) v) -
    centreCorrection δ (centreSigma Λ δ F) v)

/-- Graph node GT-CT-FP:
whenever a centre-data solution exists, the canonical Sigma is one. -/
theorem gtCtFp_sigma_mem_of_exists {Λ δ : ℝ} {F : ℝ → ℝ}
    (h : ∃ X : Triple, X ∈ classUJ Λ F 0 δ) :
    centreSigma Λ δ F ∈ classUJ Λ F 0 δ := by
  classical
  simpa only [centreSigma,dite_eq_left h] using Classical.choose_spec h

/-- Graph node GT-CT-FP (GT-CT-14 L.321–326):
the actual landed GT-CT-14 theorem discharges existence of Sigma on its
source domain, with free M and the exact delta14 threshold. -/
theorem gtCtFp_sigma_mem {Λ δ M : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hM : 4*(1+|Λ|) ≤ M) (hδ : 0 < δ) (hsmall : δ ≤ delta14 M)
    (hF : ContDiffOn ℝ 2 F (Icc 0 δ))
    (hMF : 4*(1+|Λ|+fC2Norm 0 δ F^2) ≤ M) :
    centreSigma Λ δ F ∈ classUJ Λ F 0 δ := by
  obtain ⟨S,hS,-⟩ := (GtCt14e.gtCt14 Λ hΛ M hM).2.2 0 δ hδ hsmall
  have hF' : ContDiffOn ℝ 2 F (Icc 0 (0+δ)) := by simpa only [zero_add] using hF
  exact gtCtFp_sigma_mem_of_exists ⟨S F,(hS F hF' hMF).2.2.1⟩

/-- Graph node GT-CT-FP: every solution in
the source centre-normalised C2 class has a classical C2 centre trace. -/
theorem gtCtFp_centreTrace_regular {Λ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hX : X ∈ classUJ Λ F 0 δ) : ContDiffOn ℝ 2 F (Icc 0 δ) := by
  have hm : MapsTo (fun t : ℝ => ((0:ℝ),t)) (Icc 0 δ) (deltaJ 0 δ) := by
    intro t ht
    exact ⟨le_rfl,by linarith [ht.1,ht.2],by simpa using ht.1,by simpa using ht.2⟩
  exact (hX.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hm).congr
    (fun t ht => ((hX.2.2.2.2.2.2.2 (0,t) ⟨hm ht,rfl⟩).2.2.2.2.1).symm)

/-- Graph node GT-CT-FP: every classical
centre-normalised competitor equals Sigma of its own centre trace, without
an added norm bound on the competitor. -/
theorem gtCtFp_converse_identification {Λ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hX : X ∈ classUJ Λ F 0 δ) :
    ContDiffOn ℝ 2 F (Icc 0 δ) ∧
    EqOn X.1 (centreSigma Λ δ F).1 (deltaJ 0 δ) ∧
    EqOn X.2.1 (centreSigma Λ δ F).2.1 (deltaJ 0 δ) ∧
    EqOn X.2.2 (centreSigma Λ δ F).2.2 (deltaJ 0 δ) :=
  ⟨gtCtFp_centreTrace_regular hX,
    GtCt14.gtCt14_uniqueness hδ hX (gtCtFp_sigma_mem_of_exists ⟨X,hX⟩)⟩

/-- Graph node GT-CT-FP: the scalar cone
trace is A F+K, including the vertex. All representation inputs are discharged
by the landed representation theorem for the source solution class. -/
theorem gtCtFp_coneTrace {Λ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hX : X ∈ classUJ Λ F 0 δ) :
    ∀ v ∈ Icc 0 δ, X.2.2 (v/2,v/2) =
      Gt13.centreField F (0,v)+centreCorrection δ X v := by
  intro v hv
  have hp : (v/2,v/2) ∈ deltaJ 0 δ :=
    ⟨by linarith [hv.1],by linarith [hv.2],by simp,by linarith [hv.2]⟩
  have hsrc : SmallSet2.scalarSource 0 δ X = SmallSet2.Unique.scalarSource 0 δ X := by
    funext p
    rfl
  have he := (SmallSet2.ctxRepr hδ hX).2.2 hp
  rw [hsrc] at he
  change X.2.2 (v/2,v/2) = Flat.flatA F ((0+v)/2) ((v-0)/2)+_
  simpa only [zero_add,sub_zero,centreCorrection] using he

/-- Graph node GT-CT-FP: the flat
cone map preserves the source C2 regularity on the closed interval. -/
theorem gtCtFp_flatCone_regular {δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc 0 δ)) :
    ContDiffOn ℝ 2 (fun v => Gt13.centreField F (0,v)) (Icc 0 δ) := by
  have hm : MapsTo (fun v : ℝ => (v/2,v/2)) (Icc 0 δ) (deltaJ 0 δ) := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2],by simp,by linarith [hv.2]⟩
  have hA := (GtCt14.centreA_props (t₀ := 0) hδ (by simpa using hF)).1
  have hc := hA.comp ((contDiffOn_id.div_const 2).prodMk (contDiffOn_id.div_const 2)) hm
  change ContDiffOn ℝ 2 (fun v => Flat.flatA F (v/2) (v/2)) (Icc 0 δ) at hc
  simpa only [Gt13.centreField,zero_add,sub_zero] using hc

/-- Graph node GT-CT-FP: the nonlinear cone
correction of a classical solution is C2 on the closed cone interval. -/
theorem gtCtFp_correction_regular {Λ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hδ : 0 < δ) (hX : X ∈ classUJ Λ F 0 δ) :
    ContDiffOn ℝ 2 (centreCorrection δ X) (Icc 0 δ) := by
  have hm : MapsTo (fun v : ℝ => (v/2,v/2)) (Icc 0 δ) (deltaJ 0 δ) := by
    intro v hv
    exact ⟨by linarith [hv.1],by linarith [hv.2],by simp,by linarith [hv.2]⟩
  have hs := hX.2.2.1.comp
    ((contDiffOn_id.div_const 2).prodMk (contDiffOn_id.div_const 2)) hm
  change ContDiffOn ℝ 2 (fun v => X.2.2 (v/2,v/2)) (Icc 0 δ) at hs
  have hF := gtCtFp_centreTrace_regular hX
  have ha : ContDiffOn ℝ 2 (fun v => Gt13.centreField F (0,v)) (Icc 0 δ) := by
    have hA := (GtCt14.centreA_props (t₀ := 0) hδ (by simpa using hF)).1
    have hc := hA.comp ((contDiffOn_id.div_const 2).prodMk (contDiffOn_id.div_const 2)) hm
    change ContDiffOn ℝ 2 (fun v => Flat.flatA F (v/2) (v/2)) (Icc 0 δ) at hc
    simpa only [Gt13.centreField,zero_add,sub_zero] using hc
  exact (hs.sub ha).congr (fun v hv => by
    have he := gtCtFp_coneTrace hδ hX v hv
    linarith only [he])

end CriticalCollapse.GtCore148
