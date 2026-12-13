module

public import CriticalCollapse.Proofs.Mgp282.H1Bootstrap
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set

/-- Graph node MG-H1#bootstrap, Step 8 (MASS-GAP L418–422): continuity
of the actual supremum on a varying closed radial interval, including a
zero-radius slice. Only continuity on the source domain is used. -/
lemma mgH1Bootstrap_sliceSup {I : Set ℝ} {R : ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    (hR : ContinuousOn R I) (hRn : ∀ t ∈ I, 0 ≤ R t)
    (hF : ContinuousOn F {p | p.1 ∈ I ∧ p.2 ∈ Icc 0 (R p.1)}) :
    ContinuousOn (fun t => sSup ((fun y => |F (t,y)|) '' Icc 0 (R t))) I := by
  let K := Icc (0:ℝ) 1
  have hcont : Continuous (fun p : I × K => |F (p.1, R p.1 * (p.2 : ℝ))|) := by
    apply Continuous.abs
    apply hF.comp_continuous
    · exact (continuous_subtype_val.comp continuous_fst).prodMk
        ((hR.domRestrict.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
    · intro p
      exact ⟨p.1.property, mul_nonneg (hRn p.1 p.1.property) p.2.property.1,
        (mul_le_mul_of_nonneg_left p.2.property.2 (hRn p.1 p.1.property)).trans_eq (mul_one _)⟩
  have hs : Continuous (fun t : I =>
      sSup ((fun z : K => |F (t, R t * (z : ℝ))|) '' (univ : Set K))) :=
    isCompact_univ.continuous_sSup hcont
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hs using 1
  funext t
  change sSup ((fun y => |F (t,y)|) '' Icc 0 (R t)) =
    sSup ((fun z : K => |F (t, R t * (z : ℝ))|) '' (univ : Set K))
  congr 1
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    have he : (fun z : ℝ => R t * z) '' Icc 0 1 = Icc 0 (R t) := by
      simpa using image_mul_left_Icc (hRn t t.property) (show (0:ℝ) ≤ 1 by norm_num)
    obtain ⟨z, hz, hzy⟩ := he.symm ▸ hy
    exact ⟨⟨z,hz⟩, mem_univ _, by simpa using congrArg (fun y => |F (t,y)|) hzy⟩
  · rintro ⟨z, _, rfl⟩
    refine ⟨R t * (z:ℝ), ⟨mul_nonneg (hRn t t.property) z.property.1, ?_⟩, rfl⟩
    exact (mul_le_mul_of_nonneg_left z.property.2 (hRn t t.property)).trans_eq (mul_one _)

end CriticalCollapse.Mgp282
