module

public import CriticalCollapse.Proofs.Gcc258.BncOverlap
public import CriticalCollapse.Proofs.Gcc258.BncChain

@[expose] public section
namespace CriticalCollapse.Gcc258
open Set Loc4 Loc4b

/--: the closed left strip in (rho,t)
coordinates, with endpoints lo,hi and null width delta_L. -/
def bncStrip (lo hi δ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ δ/2 ∧ lo+p.1 ≤ p.2 ∧ p.2 ≤ hi-p.1}

/--: the strip jet is the jet of Sigma on a
covering triangle; the following agreement theorem makes this choice
independent of the covering triangle, including the centre and edges. -/
noncomputable def bncStripJet {n : ℕ} (hi δ : ℝ)
    (f : ℝ → ℝ × ℝ → ℝ) (d : Fin n → Bool) (p : ℝ × ℝ) : ℝ :=
  let a := min (p.2-p.1) (hi-δ)
  ((List.ofFn d).foldr (fun j g => pd (deltaJ a δ) j g) (f a)) p

/-- Graph node BNC09-01S(b), covering: the
chosen covering triangle lies in the data interval and contains the point. -/
theorem bnc0901S_cover {lo hi δ : ℝ} (hwidth : δ ≤ hi-lo)
    {p : ℝ × ℝ} (hp : p ∈ bncStrip lo hi δ) :
    let a := min (p.2-p.1) (hi-δ)
    lo ≤ a ∧ a+δ ≤ hi ∧ p ∈ deltaJ a δ := by
  dsimp only
  have ha := min_le_left (p.2-p.1) (hi-δ)
  have hb := min_le_right (p.2-p.1) (hi-δ)
  have hc : p.2+p.1-δ ≤ min (p.2-p.1) (hi-δ) :=
    le_min (by linarith [hp.2.1]) (by linarith [hp.2.2.2])
  exact ⟨le_min (by linarith [hp.2.2.1]) (by linarith),by linarith,
    hp.1,hp.2.1,by linarith,by linarith⟩

/-- Graph node BNC09-01S(b), overlap geometry:
strictly overlapping data intervals have a positive-width common closed
triangle containing every point of the intersection. -/
theorem bnc0901S_commonTriangle {a b δ : ℝ} (hδ : 0 < δ)
    (hab : a < b+δ) (hba : b < a+δ) {p : ℝ × ℝ}
    (ha : p ∈ deltaJ a δ) (hb : p ∈ deltaJ b δ) :
    ∃ s w : ℝ, 0 < w ∧ p ∈ deltaJ s w ∧
      deltaJ s w ⊆ deltaJ a δ ∧ deltaJ s w ⊆ deltaJ b δ := by
  let s := max a b
  let e := min (a+δ) (b+δ)
  have hse : s < e := by
    dsimp [s,e]
    exact max_lt (lt_min (by linarith) hab) (lt_min hba (by linarith))
  have hsA : a ≤ s := le_max_left _ _
  have hsB : b ≤ s := le_max_right _ _
  have heA : e ≤ a+δ := min_le_left _ _
  have heB : e ≤ b+δ := min_le_right _ _
  have hpL : s+p.1 ≤ p.2 := by
    have H : s ≤ p.2-p.1 := max_le (by linarith [ha.2.2.1]) (by linarith [hb.2.2.1])
    linarith
  have hpU : p.2 ≤ e-p.1 := by
    have H : p.2+p.1 ≤ e := le_min (by linarith [ha.2.2.2]) (by linarith [hb.2.2.2])
    linarith
  refine ⟨s,e-s,by linarith,⟨ha.1,by linarith,by linarith,by linarith⟩,?_,?_⟩
  · intro q hq
    exact ⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩
  · intro q hq
    exact ⟨hq.1,by linarith [hq.2.1],by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩

/-- Graph node BNC09-01S(b), jet gluing:
compatible classical local fields have equal jets on every overlap. A
midpoint triangle handles intervals that meet at just one centre point. -/
theorem bnc0901S_patchWord {lo hi δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} {f : ℝ → ℝ × ℝ → ℝ}
    (hreg : ∀ a, lo ≤ a → a+δ ≤ hi → ContDiffOn ℝ n (f a) (deltaJ a δ))
    (hag : ∀ a b, lo ≤ a → a+δ ≤ hi → lo ≤ b → b+δ ≤ hi →
      ∀ s w, 0 < w → deltaJ s w ⊆ deltaJ a δ → deltaJ s w ⊆ deltaJ b δ →
        EqOn (f a) (f b) (deltaJ s w))
    {a b : ℝ} (haL : lo ≤ a) (haU : a+δ ≤ hi)
    (hbL : lo ≤ b) (hbU : b+δ ≤ hi) {p : ℝ × ℝ}
    (hpa : p ∈ deltaJ a δ) (hpb : p ∈ deltaJ b δ) (d : Fin n → Bool) :
    ((List.ofFn d).foldr (fun j g => pd (deltaJ a δ) j g) (f a)) p =
      ((List.ofFn d).foldr (fun j g => pd (deltaJ b δ) j g) (f b)) p := by
  let c := (a+b)/2
  have hcL : lo ≤ c := by dsimp [c]; linarith
  have hcU : c+δ ≤ hi := by dsimp [c]; linarith
  have hpc : p ∈ deltaJ c δ :=
    ⟨hpa.1,hpa.2.1,by dsimp [c]; linarith [hpa.2.2.1,hpb.2.2.1],
      by dsimp [c]; linarith [hpa.2.2.2,hpb.2.2.2]⟩
  have H (x : ℝ) (hxL : lo ≤ x) (hxU : x+δ ≤ hi)
      (hpx : p ∈ deltaJ x δ) (hxc : x < c+δ) (hcx : c < x+δ) :
      ((List.ofFn d).foldr (fun j g => pd (deltaJ x δ) j g) (f x)) p =
        ((List.ofFn d).foldr (fun j g => pd (deltaJ c δ) j g) (f c)) p := by
    obtain ⟨s,w,hw,hp,hsx,hsc⟩ := bnc0901S_commonTriangle hδ hxc hcx hpx hpc
    exact bnc0901S_words_agree hsx hsc (uniqueDiffOn_deltaJ x hδ)
      (uniqueDiffOn_deltaJ c hδ) (uniqueDiffOn_deltaJ s hw) n
      (hreg x hxL hxU) (hreg c hcL hcU)
      (hag x c hxL hxU hcL hcU s w hw hsx hsc) d hp
  have hab : a ≤ b+δ := by linarith [hpa.1,hpa.2.2.1,hpb.2.2.2]
  have hba : b ≤ a+δ := by linarith [hpa.1,hpb.2.2.1,hpa.2.2.2]
  exact (H a haL haU hpa (by dsimp [c]; linarith) (by dsimp [c]; linarith)).trans
    (H b hbL hbU hpb (by dsimp [c]; linarith) (by dsimp [c]; linarith)).symm

/-- Graph node BNC09-01S(b), global jet identification: the assembled strip jet restricts to the actual jet of every
compatible Sigma triangle, including all boundary values. -/
theorem bnc0901S_stripJet_eq {lo hi δ : ℝ} (hδ : 0 < δ) (hwidth : δ ≤ hi-lo)
    {n : ℕ} {f : ℝ → ℝ × ℝ → ℝ}
    (hreg : ∀ a, lo ≤ a → a+δ ≤ hi → ContDiffOn ℝ n (f a) (deltaJ a δ))
    (hag : ∀ a b, lo ≤ a → a+δ ≤ hi → lo ≤ b → b+δ ≤ hi →
      ∀ s w, 0 < w → deltaJ s w ⊆ deltaJ a δ → deltaJ s w ⊆ deltaJ b δ →
        EqOn (f a) (f b) (deltaJ s w))
    {a : ℝ} (haL : lo ≤ a) (haU : a+δ ≤ hi) (d : Fin n → Bool) :
    EqOn (bncStripJet hi δ f d)
      ((List.ofFn d).foldr (fun j g => pd (deltaJ a δ) j g) (f a)) (deltaJ a δ) := by
  intro p hp
  have hstrip : p ∈ bncStrip lo hi δ :=
    ⟨hp.1,hp.2.1,by linarith [hp.2.2.1],by linarith [hp.2.2.2]⟩
  obtain ⟨hcL,hcU,hpc⟩ := bnc0901S_cover hwidth hstrip
  exact bnc0901S_patchWord hδ hreg hag hcL hcU haL haU hpc hp d

end CriticalCollapse.Gcc258
