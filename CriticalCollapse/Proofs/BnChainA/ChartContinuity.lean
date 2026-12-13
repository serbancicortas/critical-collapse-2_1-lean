module

public import CriticalCollapse.Proofs.BnChainA.JacobianChart
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BNC-02(iv), parameter-dependent primitives
: joint continuity of a source integrand
on the closed parameter/coordinate rectangle gives joint continuity
of its primitive on that rectangle. No extension is an input. -/
theorem bnc02_primitive_joint_continuous {a b H : ℝ} (hab : a ≤ b) (hH : 0 ≤ H)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc a b ×ˢ Icc 0 H)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ t in (0:ℝ)..p.2, f p.1 t)
      (Icc a b ×ˢ Icc 0 H) := by
  let A := fun x : ℝ => (projIcc a b hab x : ℝ)
  let B := fun x : ℝ => (projIcc 0 H hH x : ℝ)
  have hA : Continuous A := continuous_subtype_val.comp continuous_projIcc
  have hB : Continuous B := continuous_subtype_val.comp continuous_projIcc
  have hmap : ∀ p : ℝ × ℝ, (A p.1,B p.2) ∈ Icc a b ×ˢ Icc 0 H :=
    fun p => ⟨(projIcc a b hab p.1).property,(projIcc 0 H hH p.2).property⟩
  have hext : Continuous (fun p : ℝ × ℝ => f (A p.1) (B p.2)) :=
    hf.comp_continuous ((hA.comp continuous_fst).prodMk (hB.comp continuous_snd)) hmap
  have hc : Continuous (fun p : ℝ × ℝ => ∫ t in (0:ℝ)..p.2, f (A p.1) (B t)) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun x t : ℝ => f (A x) (B t)) (μ := MeasureTheory.volume) (a₀ := 0) hext
  apply hc.continuousOn.congr
  intro p hp
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) H :=
    (Icc_subset_Icc le_rfl hp.2.2) (uIcc_of_le hp.2.1 ▸ ht)
  change f p.1 t = f (A p.1) (B t)
  have ha : A p.1 = p.1 := congrArg Subtype.val (projIcc_of_mem hab hp.1)
  have hb : B t = t := congrArg Subtype.val (projIcc_of_mem hH ht')
  rw [ha,hb]

/-- Graph node BNC-02(iv), actual coordinate continuity
(TeX L.2686, L.2779): the source
Jacobian is jointly continuous when its actual positive background
quotient is jointly continuous on the compact parameter rectangle. -/
theorem bnc02_tildeV_joint_continuous {n : ℕ} {uIn V0 εa εb : ℝ}
    {Ω r : ℝ × ℝ → ℝ} (hab : εa ≤ εb) (hεa : 0 < εa) (hV0 : 0 ≤ V0)
    (hγ : ContinuousOn (fun p : ℝ × ℝ => Ω (Elem.uEps p.1,p.2)/
      partialV (B0.regionExt uIn V0) r (Elem.uEps p.1,p.2)) (Icc εa εb ×ˢ Icc 0 V0))
    (hγpos : ∀ p ∈ Icc εa εb ×ˢ Icc 0 V0,
      0 < Ω (Elem.uEps p.1,p.2)/partialV (B0.regionExt uIn V0) r (Elem.uEps p.1,p.2)) :
    ContinuousOn (fun p : ℝ × ℝ => bnTildeV n uIn V0 Ω r p.1 p.2)
      (Icc εa εb ×ˢ Icc 0 V0) := by
  have hu : ContinuousOn (fun p : ℝ × ℝ => Elem.uEps p.1)
      (Icc εa εb ×ˢ Icc 0 V0) :=
    Elem.bn01_continuousOn.comp continuousOn_fst (fun p hp => hεa.trans_le hp.1.1)
  have hu0 : ∀ p ∈ Icc εa εb ×ˢ Icc 0 V0, 0 < |Elem.uEps p.1| := by
    intro p hp
    exact abs_pos.mpr (Elem.uEps_neg (hεa.trans_le hp.1.1)).ne
  have hnum : ContinuousOn (fun p : ℝ × ℝ => 2*|Elem.uEps p.1|^(Elem.b0c n^2))
      (Icc εa εb ×ˢ Icc 0 V0) :=
    continuousOn_const.mul (hu.abs.rpow_const (fun p hp => Or.inl (hu0 p hp).ne'))
  have hbase := hnum.div hγ (fun p hp => (hγpos p hp).ne')
  apply bnc02_primitive_joint_continuous hab hV0
  apply hbase.rpow (by fun_prop)
  intro p hp
  left
  exact (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hu0 p hp) _))
    (hγpos p hp)).ne'

/-- Graph node BNC-02(iii), actual cone-data formula
: the amplitude-scaled scalar, unchanged
radius and Raychaudhuri lapse expression are jointly continuous on
the moving cone family, in one fixed outgoing chart. -/
theorem bnc02_cone_data_joint_continuous
    {D : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    {J I : Set ℝ} (hJ : J ⊆ Ioi (0:ℝ))
    (hmap : MapsTo (fun p : ℝ × ℝ => (Elem.uEps p.1,p.2)) (J ×ˢ I) D)
    (hSlope : ∀ p ∈ J ×ˢ I, 0 < partialV D r (Elem.uEps p.1,p.2)) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ((1-p.1)*φ (Elem.uEps p.1,p.2),r (Elem.uEps p.1,p.2),
        (2:ℝ)^(p.1*(2-p.1)) *
          (Ω (Elem.uEps p.1,p.2)/partialV D r (Elem.uEps p.1,p.2))^((1-p.1)^2) *
            partialV D r (Elem.uEps p.1,p.2))) (J ×ˢ I) := by
  have hu : ContinuousOn (fun p : ℝ × ℝ => Elem.uEps p.1) (J ×ˢ I) :=
    Elem.bn01_continuousOn.comp continuousOn_fst (fun p hp => hJ hp.1)
  have hm := hu.prodMk continuousOn_snd
  have hcΩ := hs.2.2.1.continuousOn.comp hm hmap
  have hcr := hs.2.2.2.1.continuousOn.comp hm hmap
  have hcφ := hs.2.2.2.2.1.continuousOn.comp hm hmap
  have hcd := (Calc.contDiffOn_partialV hs.2.1 hs.2.2.2.1).continuousOn.comp hm hmap
  have hcγ := hcΩ.div hcd (fun p hp => (hSlope p hp).ne')
  have hpγ (p : ℝ × ℝ) (hp : p ∈ J ×ˢ I) :
      0 < Ω (Elem.uEps p.1,p.2)/partialV D r (Elem.uEps p.1,p.2) :=
    div_pos (hs.2.2.2.2.2.1 _ (hmap hp)) (hSlope p hp)
  have hcPow := hcγ.rpow (show ContinuousOn (fun p : ℝ × ℝ => (1-p.1)^2) (J ×ˢ I) by fun_prop)
    (fun p hp => Or.inl (hpγ p hp).ne')
  have hc2 : ContinuousOn (fun p : ℝ × ℝ => (2:ℝ)^(p.1*(2-p.1))) (J ×ˢ I) :=
    ((Real.continuous_const_rpow (by norm_num : (2:ℝ) ≠ 0)).comp (by fun_prop)).continuousOn
  exact (show ContinuousOn (fun p : ℝ × ℝ => 1-p.1) (J ×ˢ I) by fun_prop).mul hcφ |>.prodMk
    (hcr.prodMk ((hc2.mul hcPow).mul hcd))

/-- Graph node BNC-02(vi), source area-radius definition
: an outgoing chart bijection changes
neither the radius range nor the scalar datum read at a fixed radius.
The inverse is chosen on the actual cone sets, including their endpoints. -/
theorem bnc02_area_datum_gauge_invariant
    {I J : Set ℝ} {chart r r' φ φ' : ℝ → ℝ}
    (hchart : BijOn chart J I) (hr : InjOn r I)
    (hrule : ∀ x ∈ J, r' x = r (chart x))
    (hφrule : ∀ x ∈ J, φ' x = φ (chart x)) :
    r' '' J = r '' I ∧ ∀ ρ ∈ r '' I,
      φ' (Function.invFunOn r' J ρ) = φ (Function.invFunOn r I ρ) := by
  have himage : r' '' J = r '' I := by
    ext ρ
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨chart x,hchart.mapsTo hx,(hrule x hx).symm⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,hx,he⟩ := hchart.surjOn hy
      exact ⟨x,hx,(hrule x hx).trans (congrArg r he)⟩
  refine ⟨himage,?_⟩
  intro ρ hρ
  have hρ' : ρ ∈ r' '' J := himage.symm ▸ hρ
  have hx := Function.invFunOn_mem hρ'
  have hy := Function.invFunOn_mem hρ
  have he : chart (Function.invFunOn r' J ρ) = Function.invFunOn r I ρ := by
    apply hr (hchart.mapsTo hx) hy
    rw [← hrule _ hx,Function.invFunOn_eq hρ',Function.invFunOn_eq hρ]
  rw [hφrule _ hx,he]

/-- Graph node BNC-02(iv), continuity of the inverse family
: on a common compact parameter and
coordinate range, joint continuity and injectivity of each chart give
continuity of its inverse at every continuous target in its range.
The chart range may depend on the parameter. -/
theorem bnc02_inverse_parameter_continuous
    {J I : Set ℝ} (hJ : IsCompact J) (hI : IsCompact I)
    {F : ℝ → ℝ → ℝ} {target : ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (J ×ˢ I))
    (hinj : ∀ ε ∈ J, InjOn (F ε) I)
    (htarget : ContinuousOn target J)
    (hrange : ∀ ε ∈ J, target ε ∈ F ε '' I) :
    ContinuousOn (fun ε => Function.invFunOn (F ε) I (target ε)) J := by
  let K := J ×ˢ I
  have : CompactSpace K := isCompact_iff_compactSpace.mp (hJ.prod hI)
  let H : K → ℝ × ℝ := fun p => (p.val.1,F p.val.1 p.val.2)
  have hH : Continuous H :=
    (continuous_fst.comp continuous_subtype_val).prodMk (continuousOn_iff_continuous_domRestrict.mp hF)
  have hHinj : Function.Injective H := by
    intro p q he
    change (p.val.1,F p.val.1 p.val.2) = (q.val.1,F q.val.1 q.val.2) at he
    have h1 := congrArg (fun z : ℝ × ℝ => z.1) he
    change p.val.1 = q.val.1 at h1
    have h2 := congrArg (fun z : ℝ × ℝ => z.2) he
    change F p.val.1 p.val.2 = F q.val.1 q.val.2 at h2
    apply Subtype.ext
    apply Prod.ext
    · exact h1
    · apply hinj p.val.1 p.property.1 p.property.2 q.property.2
      rwa [← h1] at h2
  have hEmbed := (hH.isClosedEmbedding hHinj).isEmbedding
  let G : J → K := fun ε => ⟨(ε.val,Function.invFunOn (F ε.val) I (target ε.val)),
    ε.property,Function.invFunOn_mem (hrange ε.val ε.property)⟩
  have hcomp : H ∘ G = fun ε : J => (ε.val,target ε.val) := by
    funext ε
    change (ε.val,F ε.val (Function.invFunOn (F ε.val) I (target ε.val))) = (ε.val,target ε.val)
    apply Prod.ext
    · rfl
    · exact Function.invFunOn_eq (hrange ε.val ε.property)
  have hG : Continuous G := by
    apply hEmbed.continuous_iff.mpr
    rw [hcomp]
    exact continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.mp htarget)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_snd.comp continuous_subtype_val).comp hG

end CriticalCollapse.BnChainA
