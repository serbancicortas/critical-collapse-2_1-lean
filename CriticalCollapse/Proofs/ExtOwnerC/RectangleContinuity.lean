module

public import CriticalCollapse.Proofs.ExtOwnerC.Continuity
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P5IMP-DCONT, compact-rectangle topological step
: continuity of the actual quotient maximum
and improvement on every nested rectangle imply the half bound on the
entire rectangle. The moving maximum is constructed from compactness;
its continuity is proved, rather than supplied as a premise. -/
theorem p5impDcont_rectangles {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {q : ℝ × ℝ → ℝ} (hq : ContinuousOn q (Icc a b ×ˢ Icc 0 T))
    (hzero : q (b,0) = 0)
    (himprove : ∀ t ∈ Icc (0:ℝ) 1,
      (∀ p ∈ Icc (b+t*(a-b)) b ×ˢ Icc 0 (t*T), q p ≤ 1) →
      ∀ p ∈ Icc (b+t*(a-b)) b ×ˢ Icc 0 (t*T), q p ≤ 1/2) :
    ∀ p ∈ Icc a b ×ˢ Icc 0 T, q p ≤ 1/2 := by
  let J := Icc (0:ℝ) 1
  let Z := J × J
  let τ := fun t : ℝ => (projIcc 0 1 (by norm_num) t : ℝ)
  let G := fun (t : ℝ) (z : Z) => (b+τ t*(a-b)*(z.1:ℝ),τ t*T*(z.2:ℝ))
  have htau : Continuous τ := continuous_subtype_val.comp continuous_projIcc
  have htmem (t : ℝ) : τ t ∈ Icc (0:ℝ) 1 := (projIcc 0 1 (by norm_num) t).property
  have heq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : τ t = t := by
    exact congrArg Subtype.val (projIcc_of_mem _ ht)
  have hG : Continuous G.uncurry := by dsimp [G,Z]; fun_prop
  have hGmem (t : ℝ) (z : Z) : G t z ∈ Icc a b ×ˢ Icc 0 T := by
    have ht := htmem t
    have hs := z.1.property
    have hz := z.2.property
    have hts : 0 ≤ τ t*(z.1:ℝ) ∧ τ t*(z.1:ℝ) ≤ 1 :=
      ⟨mul_nonneg ht.1 hs.1,(mul_le_mul ht.2 hs.2 hs.1 (by norm_num)).trans (by norm_num)⟩
    have htz : 0 ≤ τ t*(z.2:ℝ) ∧ τ t*(z.2:ℝ) ≤ 1 :=
      ⟨mul_nonneg ht.1 hz.1,(mul_le_mul ht.2 hz.2 hz.1 (by norm_num)).trans (by norm_num)⟩
    dsimp [G]
    constructor <;> constructor <;> nlinarith
  have hqc : Continuous (fun x : ℝ × Z => q (G x.1 x.2)) :=
    hq.comp_continuous hG (fun x => hGmem x.1 x.2)
  let f := fun t : ℝ => sSup ((fun z : Z => q (G t z)) '' univ)
  have hf : Continuous f := isCompact_univ.continuous_sSup hqc
  have hmax (t : ℝ) : ∃ z : Z, f t = q (G t z) ∧ ∀ z' : Z, q (G t z') ≤ f t := by
    obtain ⟨z,_hz,he,hbound⟩ := isCompact_univ.exists_sSup_image_eq_and_ge
      (show (univ : Set Z).Nonempty from ⟨(⟨0,by norm_num [J]⟩,⟨0,by norm_num [J]⟩),mem_univ _⟩)
      (hq.comp_continuous (hG.comp (continuous_const.prodMk continuous_id))
        (fun z => hGmem t z)).continuousOn
    exact ⟨z,he,fun z' => (hbound z' (mem_univ _)).trans_eq he.symm⟩
  have h0 : f 0 = 0 := by
    obtain ⟨z,hz,_⟩ := hmax 0
    rw [hz]
    simpa [G,heq 0 (by norm_num)] using hzero
  have hrep (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (p : ℝ × ℝ) (hp : p ∈ Icc (b+t*(a-b)) b ×ˢ Icc 0 (t*T)) :
      ∃ z : Z, G t z = p := by
    by_cases ht0 : t = 0
    · subst t
      have hpu : p.1 = b := by linarith [hp.1.1,hp.1.2]
      have hpv : p.2 = 0 := by linarith [hp.2.1,hp.2.2]
      refine ⟨(⟨0,by norm_num [J]⟩,⟨0,by norm_num [J]⟩),?_⟩
      apply Prod.ext
      · simpa [G,heq 0 (by norm_num)] using hpu.symm
      · simpa [G,heq 0 (by norm_num)] using hpv.symm
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hden : 0 < t*(b-a) := mul_pos htp (sub_pos.mpr hab)
      have htd : 0 < t*T := mul_pos htp hT
      have hs : (b-p.1)/(t*(b-a)) ∈ J := by
        dsimp [J]
        constructor
        · exact div_nonneg (by linarith [hp.1.2]) hden.le
        · apply (div_le_one hden).2
          nlinarith [hp.1.1]
      have hz : p.2/(t*T) ∈ J := ⟨div_nonneg hp.2.1 htd.le,(div_le_one htd).2 hp.2.2⟩
      refine ⟨(⟨_,hs⟩,⟨_,hz⟩),?_⟩
      dsimp [G]
      rw [heq t ht]
      apply Prod.ext <;> dsimp only
      · field_simp [ht0,sub_ne_zero.mpr hab.ne']
        ring
      · field_simp [ht0,hT.ne']
  have hbound := p5impDcont_continuity hf.continuousOn h0 (by
    intro t ht hft
    obtain ⟨z,hz,_⟩ := hmax t
    have hQ : ∀ p ∈ Icc (b+t*(a-b)) b ×ˢ Icc 0 (t*T), q p ≤ 1 := by
      intro p hp
      obtain ⟨z',hz'⟩ := hrep t ht p hp
      rw [← hz']
      exact (hmax t).choose_spec.2 z' |>.trans hft
    rw [hz]
    apply himprove t ht hQ
    have hs := z.1.property
    have hv := z.2.property
    dsimp [G]
    rw [heq t ht]
    have hneg : t*(a-b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith)
    have hpos : 0 ≤ t*T := mul_nonneg ht.1 hT.le
    change (b+t*(a-b) ≤ b+t*(a-b)*(z.1:ℝ) ∧
      b+t*(a-b)*(z.1:ℝ) ≤ b) ∧ (0 ≤ t*T*(z.2:ℝ) ∧ t*T*(z.2:ℝ) ≤ t*T)
    constructor <;> constructor <;> nlinarith [hs.1,hs.2,hv.1,hv.2])
  intro p hp
  obtain ⟨z,hz⟩ := hrep 1 (by norm_num) p (by simpa using hp)
  rw [← hz]
  exact ((hmax 1).choose_spec.2 z).trans (hbound 1 (by norm_num))

end CriticalCollapse.ExtOwnerC
