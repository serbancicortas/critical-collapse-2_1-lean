module

public import CriticalCollapse.Proofs.BnChainC.CanonicalLatePieces
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Filter BnChainA Elem Geom GtCore148 GGGou2 NCData
open scoped Topology

private theorem eventually_positive {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (h0 : 0 ≤ f 0) (hd : f 0 = 0 → 0 < d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < f t := by
  by_cases h : f 0 = 0
  · have hs := hf.tendsto_slope_zero_right.eventually (lt_mem_nhds (hd h))
    filter_upwards [hs, self_mem_nhdsWithin] with t ht ht0
    change 0 < t at ht0
    have hp := mul_pos ht0 ht
    simpa [slope, h, ht0.ne'] using hp
  · exact (hf.continuousAt.continuousWithinAt) (lt_mem_nhds (lt_of_le_of_ne h0 (Ne.symm h)))

private theorem uniqueDiffWithinAt_inequalities {ι : Type} [Finite ι]
    {g : ι → ℝ × ℝ → ℝ} {p : ℝ × ℝ} {L : ι → (ℝ × ℝ →L[ℝ] ℝ)}
    (hp : ∀ i, 0 ≤ g i p) (hL : ∀ i, HasFDerivAt (g i) (L i) p)
    (hv : ∃ v, ∀ i, g i p = 0 → 0 < L i v) :
    UniqueDiffWithinAt ℝ {q | ∀ i, 0 ≤ g i q} p := by
  classical
  let S := {q | ∀ i, 0 ≤ g i q}
  let U := ⋂ i, {v | g i p = 0 → 0 < L i v}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => by
    by_cases hi : g i p = 0
    · simpa [hi] using isOpen_lt continuous_const (L i).continuous
    · simp [hi]
  have hcone : U ⊆ tangentConeAt ℝ S p := by
    intro v hv
    apply mem_tangentConeAt_of_add_smul_mem
      (l := 𝓝[>] (0 : ℝ)) (c := id) (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0))
    have hv' (i : ι) : g i p = 0 → 0 < L i v := mem_iInter.mp hv i
    have hdir (i : ι) :
        HasDerivAt (fun t : ℝ => g i (p + t • v)) (L i v) 0 := by
      have hl := (hasDerivAt_id (0 : ℝ)).smul_const v
      have hl' := hl.const_add p
      have hd : HasFDerivAt (g i) (L i) (p + (0 : ℝ) • v) := by simpa using hL i
      exact hd.comp_hasDerivAt 0 (by simpa only [id_eq,one_smul] using hl')
    have hall : ∀ i, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g i (p + t • v) := by
      intro i
      exact eventually_positive (hdir i) (by simpa using hp i) (by simpa using hv' i)
    exact (Filter.eventually_all.mpr hall).mono fun _ ht i => (ht i).le
  obtain ⟨v,hv⟩ := hv
  have hvU : v ∈ U := mem_iInter.mpr hv
  have hs : Submodule.span ℝ (tangentConeAt ℝ S p) = ⊤ :=
    (Submodule.span ℝ (tangentConeAt ℝ S p)).eq_top_of_nonempty_interior'
      ⟨v, interior_maximal (hcone.trans Submodule.subset_span) hU hvU⟩
  change UniqueDiffWithinAt ℝ S p
  rw [uniqueDiffWithinAt_iff, hs]
  exact ⟨by simp, subset_closure hp⟩

private theorem band_uniqueDiffWithinAt {a b : ℝ} {p : ℝ × ℝ}
    {l₁ l₂ h₁ h₂ : ℝ → ℝ} {L₁ L₂ H₁ H₂ : ℝ}
    (hl₁ : HasDerivAt l₁ L₁ p.1) (hl₂ : HasDerivAt l₂ L₂ p.1)
    (hh₁ : HasDerivAt h₁ H₁ p.1) (hh₂ : HasDerivAt h₂ H₂ p.1)
    (ha : a ≤ p.1) (hb : p.1 ≤ b) (hlo₁ : l₁ p.1 ≤ p.2) (hlo₂ : l₂ p.1 ≤ p.2)
    (hhi₁ : p.2 ≤ h₁ p.1) (hhi₂ : p.2 ≤ h₂ p.1)
    {x y : ℝ}
    (hx₁ : a = p.1 → 0 < x) (hx₂ : p.1 = b → x < 0)
    (hy₁ : l₁ p.1 = p.2 → L₁*x < y) (hy₂ : l₂ p.1 = p.2 → L₂*x < y)
    (hy₃ : p.2 = h₁ p.1 → y < H₁*x) (hy₄ : p.2 = h₂ p.1 → y < H₂*x) :
    UniqueDiffWithinAt ℝ
      {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 ≤ b ∧ l₁ q.1 ≤ q.2 ∧ l₂ q.1 ≤ q.2 ∧
        q.2 ≤ h₁ q.1 ∧ q.2 ≤ h₂ q.1} p := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let G := ContinuousLinearMap.snd ℝ ℝ ℝ
  let g : Fin 6 → ℝ × ℝ → ℝ :=
    ![fun q => q.1-a,fun q => b-q.1,fun q => q.2-l₁ q.1,
      fun q => q.2-l₂ q.1,fun q => h₁ q.1-q.2,fun q => h₂ q.1-q.2]
  let D : Fin 6 → (ℝ × ℝ →L[ℝ] ℝ) :=
    ![F,-F,G-L₁ • F,G-L₂ • F,H₁ • F-G,H₂ • F-G]
  have heq : {q : ℝ × ℝ | ∀ i, 0 ≤ g i q} =
      {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 ≤ b ∧ l₁ q.1 ≤ q.2 ∧ l₂ q.1 ≤ q.2 ∧
        q.2 ≤ h₁ q.1 ∧ q.2 ≤ h₂ q.1} := by
    ext q
    simp [g, Fin.forall_fin_succ, sub_nonneg]
  rw [← heq]
  apply uniqueDiffWithinAt_inequalities (L := D)
  · rw [show (∀ i, 0 ≤ g i p) ↔ p ∈ {q | ∀ i, 0 ≤ g i q} from Iff.rfl, heq]
    exact ⟨ha,hb,hlo₁,hlo₂,hhi₁,hhi₂⟩
  · intro i
    have hf := F.hasFDerivAt (x := p)
    have hg := G.hasFDerivAt (x := p)
    fin_cases i
    · exact hf.sub_const a
    · exact hf.const_sub b
    · exact hg.sub (hl₁.comp_hasFDerivAt p hf)
    · exact hg.sub (hl₂.comp_hasFDerivAt p hf)
    · exact (hh₁.comp_hasFDerivAt p hf).sub hg
    · exact (hh₂.comp_hasFDerivAt p hf).sub hg
  · refine ⟨(x,y),fun i => ?_⟩
    fin_cases i <;> simp [g,D,F,G,sub_eq_zero,sub_pos] <;> aesop

/-- Graph node BNCD-THM (BNCD-CLOSE §1.3). A positive-slope matching
curve gives unique differentiation on each early piece. The only
exception is the lower first-strip piece when it collapses to the
single initial point on the seam. -/
theorem bncdThm_early_geometry {a c X : ℝ} {C : ℝ → ℝ}
    (ha : a < c) (hX : C c ≤ X)
    (hC : ∀ u ∈ Icc a c, u < C u)
    (hM : StrictMonoOn C (Icc a c))
    (hd : ∀ u ∈ Icc a c, ∃ d > 0, HasDerivAt C d u) :
    let D := kM a c X
    (UniqueDiffOn ℝ (D ∩ {p | p.2 ≤ C p.1 ∧ p.2 ≤ c})) ∧
    (UniqueDiffOn ℝ (D ∩ {p | p.2 ≤ C p.1 ∧ c ≤ p.2})) ∧
    ((UniqueDiffOn ℝ (D ∩ {p | C p.1 ≤ p.2 ∧ p.2 ≤ C c ∧ p.2 ≤ c})) ∨
      (D ∩ {p | C p.1 ≤ p.2 ∧ p.2 ≤ C c ∧ p.2 ≤ c}) = {(a,c)}) ∧
    (UniqueDiffOn ℝ (D ∩ {p | C p.1 ≤ p.2 ∧ p.2 ≤ C c ∧ c ≤ p.2})) := by
  intro D
  have hc := hC c ⟨ha.le,le_rfl⟩
  have shapes :
      (D ∩ {p | p.2 ≤ C p.1 ∧ p.2 ≤ c}) =
        {p | a ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.1 ≤ p.2 ∧ p.2 ≤ C p.1 ∧ p.2 ≤ c} ∧
      (D ∩ {p | p.2 ≤ C p.1 ∧ c ≤ p.2}) =
        {p | a ≤ p.1 ∧ p.1 ≤ c ∧ c ≤ p.2 ∧ c ≤ p.2 ∧ p.2 ≤ C p.1 ∧ p.2 ≤ C p.1} ∧
      (D ∩ {p | C p.1 ≤ p.2 ∧ p.2 ≤ C c ∧ p.2 ≤ c}) =
        {p | a ≤ p.1 ∧ p.1 ≤ c ∧ C p.1 ≤ p.2 ∧ C p.1 ≤ p.2 ∧ p.2 ≤ c ∧ p.2 ≤ c} ∧
      (D ∩ {p | C p.1 ≤ p.2 ∧ p.2 ≤ C c ∧ c ≤ p.2}) =
        {p | a ≤ p.1 ∧ p.1 ≤ c ∧ C p.1 ≤ p.2 ∧ c ≤ p.2 ∧ p.2 ≤ C c ∧ p.2 ≤ C c} := by
    refine ⟨?_,?_,?_,?_⟩ <;> ext p <;>
      change (a ≤ p.1 ∧ p.1 ≤ c ∧ p.1 ≤ p.2 ∧ p.2 ≤ X) ∧ _ ↔ _
    · constructor
      · rintro ⟨⟨h₁,h₂,h₃,_⟩,h₄,h₅⟩
        exact ⟨h₁,h₂,h₃,h₃,h₄,h₅⟩
      · rintro ⟨h₁,h₂,h₃,_,h₄,h₅⟩
        exact ⟨⟨h₁,h₂,h₃,h₅.trans (hc.le.trans hX)⟩,h₄,h₅⟩
    · constructor
      · rintro ⟨⟨h₁,h₂,_,_⟩,h₃,h₄⟩
        exact ⟨h₁,h₂,h₄,h₄,h₃,h₃⟩
      · rintro ⟨h₁,h₂,h₃,_,h₄,_⟩
        exact ⟨⟨h₁,h₂,h₂.trans h₃,h₄.trans
          ((hM.monotoneOn ⟨h₁,h₂⟩ ⟨ha.le,le_rfl⟩ h₂).trans hX)⟩,h₄,h₃⟩
    · constructor
      · rintro ⟨⟨h₁,h₂,_,_⟩,h₃,_,h₄⟩
        exact ⟨h₁,h₂,h₃,h₃,h₄,h₄⟩
      · rintro ⟨h₁,h₂,h₃,_,h₄,_⟩
        exact ⟨⟨h₁,h₂,(hC _ ⟨h₁,h₂⟩).le.trans h₃,h₄.trans (hc.le.trans hX)⟩,
          h₃,h₄.trans hc.le,h₄⟩
    · constructor
      · rintro ⟨⟨h₁,h₂,_,_⟩,h₃,h₄,h₅⟩
        exact ⟨h₁,h₂,h₃,h₅,h₄,h₄⟩
      · rintro ⟨h₁,h₂,h₃,h₄,h₅,_⟩
        exact ⟨⟨h₁,h₂,(hC _ ⟨h₁,h₂⟩).le.trans h₃,h₅.trans hX⟩,h₃,h₅,h₄⟩
  rw [shapes.1,shapes.2.1,shapes.2.2.1,shapes.2.2.2]
  refine ⟨?_,?_,?_,?_⟩
  · rintro p ⟨hl,hu,hl₁,hl₂,hh₁,hh₂⟩
    obtain ⟨d,hd0,hd⟩ := hd p.1 ⟨hl,hu⟩
    have hCp := hC p.1 ⟨hl,hu⟩
    let x : ℝ := if p.1 = c then -1 else 1
    let y : ℝ := if p.1 = c then -(1/2) else if p.1 = p.2 then 2 else -1
    refine band_uniqueDiffWithinAt (hasDerivAt_id _) (hasDerivAt_id _) hd
      (hasDerivAt_const _ _) hl hu hl₁ hl₂ hh₁ hh₂ (x := x) (y := y) ?_ ?_ ?_ ?_ ?_ ?_
    · intro he
      have hne : p.1 ≠ c := by linarith
      norm_num [x,hne]
    · intro he
      norm_num [x,he]
    · intro he
      change p.1 = p.2 at he
      by_cases h : p.1 = c
      · norm_num [x,y,h]
      · norm_num [x,y,ite_eq_right h,ite_eq_left he]
    · intro he
      change p.1 = p.2 at he
      by_cases h : p.1 = c
      · norm_num [x,y,h]
      · norm_num [x,y,ite_eq_right h,ite_eq_left he]
    · intro he
      have hp : p.1 ≠ p.2 := by linarith
      have hne : p.1 ≠ c := by
        intro h
        rw [h] at he
        linarith
      norm_num [x,y,hne,hp]
      linarith
    · intro he
      change p.2 = c at he
      by_cases h : p.1 = c
      · norm_num [x,y,h]
      · have hp : p.1 ≠ p.2 := fun h' => h (h'.trans he)
        norm_num [x,y,h,hp]
  · rintro p ⟨hl,hu,hl₁,hl₂,hh₁,hh₂⟩
    obtain ⟨d,hd0,hd⟩ := hd p.1 ⟨hl,hu⟩
    let x : ℝ := if p.1 = c then -1 else 1
    let y : ℝ := if p.1 = c then (if p.2 = c then 1 else -d-1) else d/2
    refine band_uniqueDiffWithinAt (hasDerivAt_const _ _) (hasDerivAt_const _ _) hd hd
      hl hu hl₁ hl₂ hh₁ hh₂ (x := x) (y := y) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intro he
    all_goals by_cases h : p.1 = c <;> by_cases h' : p.2 = c <;>
      simp only [x,y,h,h',ite_true,ite_false,mul_one,mul_neg]
    all_goals first | linarith | exact (h (by linarith)).elim | exact (h' (by linarith)).elim |
      (rw [h] at he; linarith)
  · by_cases hdeg : C a = c
    · right
      ext p
      simp only [mem_ofPred_eq,mem_singleton_iff]
      constructor
      · rintro ⟨hl,hu,hlo,_,hhi,_⟩
        have hp : p.1 = a := by
          by_contra hn
          have hc' := hM (show a ∈ Icc a c from ⟨le_rfl,ha.le⟩)
            (show p.1 ∈ Icc a c from ⟨hl,hu⟩) (lt_of_le_of_ne hl (Ne.symm hn))
          linarith
        apply Prod.ext hp
        rw [hp,hdeg] at hlo
        exact le_antisymm hhi hlo
      · rintro rfl
        exact ⟨le_rfl,ha.le,hdeg.le,hdeg.le,le_rfl,le_rfl⟩
    · left
      rintro p ⟨hl,hu,hl₁,hl₂,hh₁,hh₂⟩
      obtain ⟨d,hd0,hd⟩ := hd p.1 ⟨hl,hu⟩
      let x : ℝ := if p.1 = a then 1 else -1
      let y : ℝ := if p.1 = a then (if p.2 = c then -1 else d+1) else -d/2
      refine band_uniqueDiffWithinAt hd hd (hasDerivAt_const _ _) (hasDerivAt_const _ _)
        hl hu hl₁ hl₂ hh₁ hh₂ (x := x) (y := y) ?_ ?_ ?_ ?_ ?_ ?_
      all_goals intro he
      all_goals by_cases h : p.1 = a <;> by_cases h' : p.2 = c <;>
        simp only [x,y,h,h',ite_true,ite_false,mul_one,mul_neg]
      all_goals first | linarith | exact (h (by linarith)).elim |
        exact (h' (by linarith)).elim | exact (hdeg (by rw [← h]; linarith)).elim
  · rintro p ⟨hl,hu,hl₁,hl₂,hh₁,hh₂⟩
    obtain ⟨d,hd0,hd⟩ := hd p.1 ⟨hl,hu⟩
    have hCp := hM ⟨hl,hu⟩ (show c ∈ Icc a c from ⟨ha.le,le_rfl⟩)
    let x : ℝ := if p.1 = c then -1 else 1
    let y : ℝ := if p.1 = c then -d/2 else if p.2 = C c then -1 else d+1
    refine band_uniqueDiffWithinAt hd (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) hl hu hl₁ hl₂ hh₁ hh₂ (x := x) (y := y) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intro he
    all_goals by_cases h : p.1 = c <;> by_cases h' : p.2 = C c <;>
      simp only [x,y,h,h',ite_true,ite_false,mul_one,mul_neg]
    all_goals first | linarith | exact (h (by linarith)).elim | exact (h' (by linarith)).elim |
      (have ht := hCp (lt_of_le_of_ne hu h); linarith) |
      (rw [h] at hl₁; linarith)

private theorem neg_power_hasDerivAt {t k q : ℝ} (ht : t < 0)
    (hk : 0 < k) (hq : 0 < q) :
    ∃ d > 0, HasDerivAt (fun u : ℝ => -k * |u|^q) d t := by
  have hp := ((hasDerivAt_id t).neg.rpow_const
    (p := q) (Or.inl (neg_ne_zero.mpr ht.ne))).const_mul (-k)
  refine ⟨k*(q*(-t)^(q-1)),mul_pos hk (mul_pos hq (Real.rpow_pos_of_pos (neg_pos.mpr ht) _)),?_⟩
  have hh := hp.congr_of_eventuallyEq (f₁ := fun u : ℝ => -k * |u|^q) (by
    filter_upwards [gt_mem_nhds ht] with u hu
    change -k * |u|^q = -k * (-u)^q
    rw [abs_of_neg hu])
  convert hh using 1
  simp only [Pi.neg_apply,id_eq]
  ring

/-- Graph node BNCD-THM (BNCD-CLOSE §§1.3 and 3.5). In the fixed
common coordinate, the derivative words on the nondegenerate early
pieces agree with those in the retained polygon, including at the
curve and seam. A collapsed first-strip piece is a singleton and
has only the zero Lean within-set derivative. -/
theorem bncdThm_early_piece_derivatives {n : ℕ} (hn : 4 ≤ n)
    {Λ a vStar ε X : ℝ} (hΛ : Λ < 0) (hChart : uEps ε ≤ vStar)
    (hvStar : vStar < 0) (hε : ε ∈ Ioo 0 1) (ha : a < uEps ε)
    (hSmall : |a| < (curveCoeffEps (b0c n) Λ ε) ^
      (-(1 / ((cEps (b0c n) ε)^2+1))))
    (hX : bnc01CommonCoordinate n vStar 0 ≤ X) :
    let D := kM a (uEps ε) X
    let P := bncdClosedPiece n Λ a vStar ε X
    let s := bnc01CommonCoordinate n vStar
      (coordV n (vCurveEps (b0c n) Λ ε (uEps ε)))
    ∀ i : Fin 6, i.val < 4 →
      P i ⊆ kM a (uEps ε) s ∧
      ((UniqueDiffOn ℝ (P i) ∧
        ∀ (w : List Bool) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ w.length f D →
          EqOn (wordPartial (P i) w f) (wordPartial D w f) (P i)) ∨
        P i = {(a,uEps ε)}) := by
  intro D P s i hi
  let c := uEps ε
  let H := bnc01CommonCoordinate n vStar
  let v := vCurveEps (b0c n) Λ ε
  let C := fun u => H (coordV n (v u))
  have hn₁ : 1 ≤ n := by omega
  have hc0 : c < 0 := uEps_neg hε.1
  have hce : cEps (b0c n) ε ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hε.2.ne') (b0Par_c_pos n hn).ne'
  obtain ⟨hH,hHm,hHd⟩ := bnc01_common_smooth hn₁ hvStar
  have hcn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < (1 : ℝ) / (2*(n:ℝ)) := by positivity
  have hNeg (u : ℝ) (hu : u ≤ c) : v u < 0 :=
    vCurveEps_neg _ _ _ _ hΛ hce (hu.trans_lt hc0)
  have hC (u : ℝ) (hu : u ∈ Icc a c) : u < C u := by
    have h0 : u < 0 := hu.2.trans_lt hc0
    have hlt := vCurveEps_gt_u_onInterval hΛ hce (ha.trans hc0) hc0 hSmall u hu
    have hj : H (B0.b0Vchart n u) < C u :=
      hHm ((B0.b0Vchart_lt_iff hn₁ h0 (hNeg u hu.2)).mpr hlt)
    rw [show H (B0.b0Vchart n u) = u from
      bnc01_common_centre hn₁ hvStar (hu.2.trans hChart)] at hj
    exact hj
  have hd (u : ℝ) (hu : u ∈ Icc a c) : ∃ d > 0, HasDerivAt C d u := by
    have hExp : 0 < 1 + alphaEps (b0c n) ε / (cEps (b0c n) ε)^2 := by
      unfold alphaEps
      positivity
    have hK : 0 < curveCoeffEps (b0c n) Λ ε := by
      unfold curveCoeffEps
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
    obtain ⟨du,hdu,hv⟩ := neg_power_hasDerivAt (k := curveCoeffEps (b0c n) Λ ε)
      (q := 1 + alphaEps (b0c n) ε / (cEps (b0c n) ε)^2) (hu.2.trans_lt hc0)
      hK hExp
    have hv' : HasDerivAt v du u := by
      convert hv using 1
      ext t
      dsimp [v,vCurveEps,curveCoeffEps]
      ring
    obtain ⟨dv,hdv,hV⟩ := neg_power_hasDerivAt (k := 1) (q := 1/(2*(n:ℝ)))
      (hNeg u hu.2) (by norm_num) hq
    have hV' : HasDerivAt (coordV n) dv (v u) := by
      unfold coordV
      simpa only [neg_one_mul] using hV
    have hHd' : HasDerivAt H (deriv H (coordV n (v u))) (coordV n (v u)) :=
      ((hH.differentiable (by simp)) _).hasDerivAt
    refine ⟨deriv H (coordV n (v u)) * (dv * du),mul_pos (hHd _) (mul_pos hdv hdu),?_⟩
    exact hHd'.comp u (hV'.comp u hv')
  have hCM : StrictMonoOn C (Icc a c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a c)
    · intro u hu
      obtain ⟨d,_,hd⟩ := hd u hu
      exact hd.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨d,hd0,hd⟩ := hd u (interior_subset hu)
      rwa [hd.deriv]
  have hs0 : s < H 0 := hHm (SmallB151.coordV_neg (hNeg c le_rfl))
  have hcS : c < s := hC c ⟨ha.le,le_rfl⟩
  have hD : UniqueDiffOn ℝ D :=
    LocRi191.gtContU_uniqueDiff_kM ha (hcS.trans (hs0.trans_le hX))
  have hseam : H (coordV n c) = c := bnc01_common_centre hn₁ hvStar hChart
  obtain ⟨h0,h1,h2,h3⟩ := bncdThm_early_geometry ha (hs0.le.trans hX) hC hCM hd
  have transfer (i : Fin 6) (hP : UniqueDiffOn ℝ (P i)) :
      UniqueDiffOn ℝ (P i) ∧
      ∀ (w : List Bool) {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ w.length f D →
        EqOn (wordPartial (P i) w f) (wordPartial D w f) (P i) :=
    ⟨hP, fun w _ hf p hp => gt22_words_subset (fun _ hq => hq.1) hP hD w hf hp⟩
  have hTop (p : ℝ × ℝ) (hp : p ∈ D) :
      C p.1 ≤ s := hCM.monotoneOn ⟨hp.1,hp.2.1⟩ ⟨ha.le,le_rfl⟩ hp.2.1
  fin_cases i
  · exact ⟨fun p hp => ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2.1.trans (hTop p hp.1)⟩,
      Or.inl (transfer 0 (by simpa [P,bncdClosedPiece,C,H,c,hseam] using h0))⟩
  · exact ⟨fun p hp => ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2.1.trans (hTop p hp.1)⟩,
      Or.inl (transfer 1 (by simpa [P,bncdClosedPiece,C,H,c,hseam] using h1))⟩
  · refine ⟨fun p hp => ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2.2.1⟩,?_⟩
    rcases h2 with h2 | h2
    · exact Or.inl (transfer 2 (by simpa [P,bncdClosedPiece,C,H,c,hseam] using h2))
    · exact Or.inr (by simpa [P,bncdClosedPiece,C,H,c,hseam] using h2)
  · exact ⟨fun p hp => ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2.2.1⟩,
      Or.inl (transfer 3 (by simpa [P,bncdClosedPiece,C,H,c,hseam] using h3))⟩
  · norm_num at hi
  · norm_num at hi

end CriticalCollapse.BnChainC
