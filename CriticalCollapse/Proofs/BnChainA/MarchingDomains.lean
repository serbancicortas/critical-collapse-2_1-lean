module

public import CriticalCollapse.Proofs.BnChainA.MarchingGlue
public import CriticalCollapse.Proofs.Bnc293.MarchingGeometry

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set

/-- The source partial marching domain U_k, in original null coordinates
. The second width is x_k. -/
def bncMarchDomain (c H ρ x : ℝ) : Set (ℝ × ℝ) :=
  (Icc (c-H) c ×ˢ Icc c (c+ρ)) ∪ (Icc (c-x) c ×ˢ Icc c (c+H))

/-- The source new strip W, clipped to Q_H, in original null coordinates
. -/
def bncMarchStrip (c H ρ s e : ℝ) : Set (ℝ × ℝ) :=
  Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+H)

/-- Graph node BNC09-Rp-LOC#marching, exact domain extension
. The old domain and the clipped strip have
precisely the next partial domain as union. -/
theorem bnc09RpLoc_march_domain_union {c H ρ x s e : ℝ}
    (hρ : 0 < ρ) (_hρH : ρ ≤ H) (hs : 0 ≤ s) (hsx : s ≤ x)
    (hxe : x ≤ e) (heH : e ≤ H) :
    bncMarchDomain c H ρ x ∪ bncMarchStrip c H ρ s e = bncMarchDomain c H ρ e := by
  ext p
  simp only [bncMarchDomain,bncMarchStrip,mem_union,mem_prod,mem_Icc]
  constructor
  · rintro ((hb | hr) | hw)
    · exact Or.inl hb
    · exact Or.inr ⟨⟨by linarith [hr.1.1],hr.1.2⟩,hr.2⟩
    · exact Or.inr ⟨⟨hw.1.1,by linarith [hw.1.2]⟩,⟨by linarith [hw.2.1],hw.2.2⟩⟩
  · rintro (hb | hr)
    · exact Or.inl (Or.inl hb)
    · by_cases hv : p.2 ≤ c+ρ
      · exact Or.inl (Or.inl ⟨⟨by linarith [hr.1.1],hr.1.2⟩,⟨hr.2.1,hv⟩⟩)
      · by_cases hu : c-x ≤ p.1
        · exact Or.inl (Or.inr ⟨⟨hu,hr.1.2⟩,hr.2⟩)
        · exact Or.inr ⟨⟨hr.1.1,by linarith⟩,⟨by linarith,hr.2.2⟩⟩

/-- Graph node BNC09-Rp-LOC#marching, the two literal overlaps
. Both are rectangles of positive width during
every positive-width induction step. -/
theorem bnc09RpLoc_march_overlap {c H ρ x s e : ℝ}
    (hρ : 0 < ρ) (hρH : ρ < H) (hs : 0 ≤ s) (_hsx : s < x)
    (hxe : x ≤ e) (heH : e ≤ H) :
    bncMarchDomain c H ρ x ∩ bncMarchStrip c H ρ s e =
      (Icc (c-e) (c-s) ×ˢ Icc (c+ρ/2) (c+ρ)) ∪
      (Icc (c-x) (c-s) ×ˢ Icc (c+ρ/2) (c+H)) := by
  ext p
  simp only [bncMarchDomain,bncMarchStrip,mem_union,mem_inter_iff,mem_prod,mem_Icc]
  constructor
  · rintro ⟨hb | hr,hw⟩
    · exact Or.inl ⟨hw.1,⟨hw.2.1,hb.2.2⟩⟩
    · exact Or.inr ⟨⟨hr.1.1,hw.1.2⟩,hw.2⟩
  · rintro (hb | hr)
    · exact ⟨Or.inl ⟨⟨by linarith [hb.1.1],by linarith [hb.1.2]⟩,
        ⟨by linarith [hb.2.1],hb.2.2⟩⟩,⟨hb.1,⟨hb.2.1,by linarith [hb.2.2]⟩⟩⟩
    · exact ⟨Or.inr ⟨⟨hr.1.1,by linarith [hr.1.2]⟩,
        ⟨by linarith [hr.2.1],hr.2.2⟩⟩,
        ⟨⟨by linarith [hr.1.1],hr.1.2⟩,hr.2⟩⟩

/-- Graph node BNC09-Rp-LOC#marching, overlap calculus
: the actual overlap is full-dimensional,
including its closed edges, so field agreement determines all jets. -/
theorem bnc09RpLoc_march_overlap_uniqueDiff {c H ρ x s e : ℝ}
    (hρ : 0 < ρ) (hρH : ρ < H) (hs : 0 ≤ s) (hsx : s < x)
    (hxe : x ≤ e) (heH : e ≤ H) :
    UniqueDiffOn ℝ (bncMarchDomain c H ρ x ∩ bncMarchStrip c H ρ s e) := by
  rw [bnc09RpLoc_march_overlap hρ hρH hs hsx hxe heH]
  have hu₁ : c-e < c-s := by linarith
  have hu₂ : c-x < c-s := by linarith
  have hv₁ : c+ρ/2 < c+ρ := by linarith
  have hv₂ : c+ρ/2 < c+H := by linarith
  intro p hp
  rcases hp with hp | hp
  · exact (((uniqueDiffOn_Icc hu₁).prod (uniqueDiffOn_Icc hv₁)) p hp).mono subset_union_left
  · exact (((uniqueDiffOn_Icc hu₂).prod (uniqueDiffOn_Icc hv₂)) p hp).mono subset_union_right

/-- Graph node BNC09-Rp-LOC#marching, literal finite induction
. A property preserved by each source strip
extension, with the first strip constructed separately, holds on Q_H
after at most ceil(2H/a) steps. No zero-width solution is required. -/
theorem bnc09RpLoc_finite_march {a H : ℝ} (ha : 0 < a) (hH : 0 < H)
    (P : ℝ → Prop) (hfirst : P (min a H))
    (hstep : ∀ x, 0 < x → x < H → P x → P (min (max (x-a/2) 0+a) H)) :
    P H := by
  let x : ℕ → ℝ := fun n => Nat.rec 0 (fun _ t => min (max (t-a/2) 0+a) H) n
  have hx0 : x 0=0 := rfl
  have hxnext (n : ℕ) : x (n+1)=min (max (x n-a/2) 0+a) H := rfl
  have hxH (n : ℕ) : x n ≤ H := by
    cases n with
    | zero => exact hH.le
    | succ n => exact min_le_right _ _
  have hxpos (n : ℕ) : 0 < x (n+1) := by
    rw [hxnext]
    exact lt_min (by linarith [le_max_right (x n-a/2) 0]) hH
  have hxprop (n : ℕ) : P (x (n+1)) := by
    induction n with
    | zero =>
      have he : x 1=min a H := by
        rw [show x 1=x (0+1) from rfl,hxnext 0,hx0,max_eq_right (by linarith : (0:ℝ)-a/2 ≤ 0),zero_add]
      simpa only [he] using hfirst
    | succ n ih =>
      by_cases ht : x (n+1) < H
      · exact hstep _ (hxpos n) ht ih
      · have he : x (n+1)=H := le_antisymm (hxH (n+1)) (le_of_not_gt ht)
        have hn : x (n+1+1)=H := by
          rw [hxnext (n+1),he,min_eq_right]
          linarith [le_max_left (H-a/2) 0]
        rw [hn]
        rwa [he] at ih
  have endx : x ⌈2*H/a⌉₊=H := Bnc293.bnc09RpLoc_march_termination ha hH hx0 hxH
    (fun n => by rw [hxnext]; exact Bnc293.bnc09RpLoc_march_step _ _ _)
  have hc : 0 < ⌈2*H/a⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have hp := hxprop m
  change P (x (Nat.succ m)) at hp
  rw [← hm,endx] at hp
  exact hp

end CriticalCollapse.BnChainA
