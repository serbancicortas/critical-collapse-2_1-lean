module

public import CriticalCollapse.Proofs.Upg277.TensorSeminorms
public import CriticalCollapse.Proofs.GC3.Cls
public import CriticalCollapse.Proofs.GtCt14d.Calculus

@[expose] public section
namespace CriticalCollapse.Upg277
open Set Loc4b ZClass

/-- Graph node C3-UPG(iv), numerical chart lift formula
: every within-domain word of G(t+s rho)
is the corresponding product of the constant line coefficients times
the one-dimensional within derivative of G. -/
theorem c3Upg_lift_word {S : Set (ℝ × ℝ)} {I : Set ℝ} {G : ℝ → ℝ} {s : ℝ}
    (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I)
    (hm : ∀ q ∈ S, q.2+s*q.1 ∈ I) (w : List Bool)
    (hG : ContDiffOn ℝ w.length G I) :
    EqOn (w.foldr (fun b f => pd S b f) (fun q => G (q.2+s*q.1)))
      (fun q => (w.map (fun b => if b then s else 1)).prod*
        iteratedDerivWithin w.length G I (q.2+s*q.1)) S := by
  induction w with
  | nil => intro q hq; simp
  | cons b w ih =>
    have hGl : ContDiffOn ℝ w.length G I := hG.of_le (by norm_cast; simp)
    have he := ih hGl
    let c := (w.map (fun b => if b then s else 1)).prod
    let g := iteratedDerivWithin w.length G I
    have hg : DifferentiableOn ℝ g I :=
      hG.differentiableOn_iteratedDerivWithin (by norm_cast; simp) hI
    have hl : DifferentiableOn ℝ (fun q : ℝ × ℝ => g (q.2+s*q.1)) S :=
      hg.comp (by fun_prop) hm
    intro q hq
    change pd S b (w.foldr (fun b f => pd S b f) (fun q => G (q.2+s*q.1))) q = _
    rw [GC3.pd_congr he b hq]
    change pd S b (fun q => c*g (q.2+s*q.1)) q = _
    rw [GtCt14.pd_const_mul hS hl c b hq]
    dsimp only
    rw [GC3.pd_lift hS hm hg b hq]
    simp only [List.map_cons,List.prod_cons,List.length_cons,iteratedDerivWithin_succ]
    dsimp [c,g]
    ring

/-- Graph node C3-UPG(iv), low chart lift supremum
: a one-dimensional jet cap gives the full
lifted tensor cap with explicit coefficient 2^n. -/
theorem c3Upg_lift_tensor_norm_le {n : ℕ} {S : Set (ℝ × ℝ)} {I : Set ℝ}
    {G : ℝ → ℝ} {s B : ℝ}
    (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I) (hs : |s| ≤ 1) (hB : 0 ≤ B)
    (hm : ∀ q ∈ S, q.2+s*q.1 ∈ I) (hG : ContDiffOn ℝ n G I)
    (hb : ∀ t ∈ I, |iteratedDerivWithin n G I t| ≤ B)
    {x : ℝ × ℝ} (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ n (fun q : ℝ × ℝ => G (q.2+s*q.1)) S x‖ ≤ (2:ℝ)^n*B := by
  have hf : ContDiffOn ℝ n (fun q : ℝ × ℝ => G (q.2+s*q.1)) S := hG.comp (by fun_prop) hm
  apply c3Upg_multilinear_norm_le _ hB
  intro d
  let w := List.ofFn (fun i => decide (d i=0))
  have hw : w.length=n := List.length_ofFn
  have he := Cxt273.fieldPartial_eq_foldr hS hf d hx
  change _ = w.foldr (fun b f => pd S b f) (fun q => G (q.2+s*q.1)) x at he
  change |Inv.fieldPartial n S (fun q => G (q.2+s*q.1)) x d| ≤ B
  change Inv.fieldPartial n S (fun q => G (q.2+s*q.1)) x d = _ at he
  rw [he,c3Upg_lift_word hS hI hm w (by simpa only [hw] using hG) hx,abs_mul]
  have hc : |(w.map (fun b => if b then s else 1)).prod| ≤ 1 := by
    induction w with
    | nil => norm_num
    | cons b w ih =>
      simp only [List.map_cons,List.prod_cons,abs_mul]
      have hb' : |if b then s else (1:ℝ)| ≤ 1 := by cases b <;> simp_all
      simpa only [one_mul] using mul_le_mul hb' ih (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  rw [hw]
  exact (mul_le_mul hc (hb _ (hm x hx)) (abs_nonneg _) (by norm_num)).trans_eq (one_mul B)

end CriticalCollapse.Upg277
