module

public import CriticalCollapse.Proofs.BnChainA.WaveJetLimit
public import CriticalCollapse.Proofs.Upg277.TensorCoordinates
public import CriticalCollapse.Proofs.B0ChainA.GluePasting

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Loc4Thm171 CentreExt Bnc04b

/-- Graph node BNC09-Rp-LOC#limit-c3, actual multilinear seam jets
: reference agreement on positive-width
rectangles and uniform jet convergence identify every multilinear
derivative at the seam. No seam derivative equality is an input. -/
theorem bnc09RpLoc_seam_jets {c η η₀ : ℝ} {k : ℕ}
    (hη : 0 < η) (hηη₀ : η ≤ η₀)
    {fn : ℕ → ℝ × ℝ → ℝ} {f fS : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) (bncQuadrant c η))
    (hf : ContDiffOn ℝ k f (bncQuadrant c η))
    (hS : ContDiffOn ℝ k fS (centreTriangle (c-η₀) (c+η₀)))
    (hl : UniformJetLimit k (bncQuadrant c η) fn f)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρη : ∀ n, ρ n ≤ η)
    (hbase : ∀ n, EqOn (fn n) fS (Icc (c-η) c ×ˢ Icc c (c+ρ n))) :
    ∀ u ∈ Icc (c-η) c, ∀ j ≤ k,
      iteratedFDerivWithin ℝ j f (bncQuadrant c η) (u,c) =
      iteratedFDerivWithin ℝ j fS (centreTriangle (c-η₀) (c+η₀)) (u,c) := by
  let Q := bncQuadrant c η
  let S := centreTriangle (c-η₀) (c+η₀)
  have hQ : UniqueDiffOn ℝ Q := (Bnc04d.bnc0904_closed_calculus c hη).1
  have huS : UniqueDiffOn ℝ S := uniqueDiffOn_centreTriangle (by linarith)
  intro u hu j hj
  have hp : (u,c) ∈ Q := ⟨hu,le_rfl,by linarith⟩
  have hsource (n : ℕ) : iteratedFDerivWithin ℝ j (fn n) Q (u,c)=
      iteratedFDerivWithin ℝ j fS S (u,c) := by
    let R := Icc (c-η) c ×ˢ Icc c (c+ρ n)
    have hR : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc (by linarith : c-η<c)).prod
      (uniqueDiffOn_Icc (by linarith [hρ n] : c<c+ρ n))
    have hRQ : R ⊆ Q := by
      intro p hp'
      exact ⟨hp'.1,hp'.2.1,by linarith [hp'.2.2,hρη n]⟩
    have hRS : R ⊆ S := by
      intro p hp'
      exact ⟨by linarith [hp'.1.1],hp'.1.2.trans hp'.2.1,
        by linarith [hp'.2.2,hρη n]⟩
    have hpR : (u,c) ∈ R := ⟨hu,le_rfl,by linarith [hρ n]⟩
    have a := iteratedFDerivWithin_subset hRQ hR hQ
      ((hfn n).of_le (by exact_mod_cast hj)) hpR
    have b := iteratedFDerivWithin_subset hRS hR huS
      (hS.of_le (by exact_mod_cast hj)) hpR
    exact a.symm.trans ((iteratedFDerivWithin_congr (hbase n) hpR j).trans b)
  have hcoord (d : Fin j → Fin 2) :
      Inv.fieldPartial j Q f (u,c) d=Inv.fieldPartial j S fS (u,c) d := by
    have hh := uniformJetLimit_fieldPartial hQ
      (fun n => (hfn n).of_le (by exact_mod_cast hj))
      (hf.of_le (by exact_mod_cast hj)) (uniformJetLimit_mono hj hl) (u,c) hp d
    have he : (fun n => Inv.fieldPartial j Q (fn n) (u,c) d)=
        fun _ => Inv.fieldPartial j S fS (u,c) d := by
      funext n
      exact congrArg (fun M => M (fun i => Inv.coordDir (d i))) (hsource n)
    rw [he] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have hb := Upg277.c3Upg_multilinear_norm_le
    (iteratedFDerivWithin ℝ j f Q (u,c)-iteratedFDerivWithin ℝ j fS S (u,c))
    (show (0:ℝ) ≤ 0 from le_rfl) (fun d => by
      change |Inv.fieldPartial j Q f (u,c) d-Inv.fieldPartial j S fS (u,c) d| ≤ 0
      rw [hcoord,sub_self,abs_zero])
  simpa only [mul_zero] using hb

/-- Graph node BNC09-Rp-LOC#limit-c3, source triangle/quadrant
pasting. The actual limiting field pasted with
the reference is classically Ck on their union, including both seam
endpoints; all seam jets are derived from the approximants. -/
theorem bnc09RpLoc_paste_reference {c η η₀ : ℝ} {k : ℕ}
    (hη : 0 < η) (hηη₀ : η ≤ η₀)
    {fn : ℕ → ℝ × ℝ → ℝ} {f fS : ℝ × ℝ → ℝ}
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) (bncQuadrant c η))
    (hf : ContDiffOn ℝ k f (bncQuadrant c η))
    (hS : ContDiffOn ℝ k fS (centreTriangle (c-η₀) (c+η₀)))
    (hl : UniformJetLimit k (bncQuadrant c η) fn f)
    {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) (hρη : ∀ n, ρ n ≤ η)
    (hbase : ∀ n, EqOn (fn n) fS (Icc (c-η) c ×ˢ Icc c (c+ρ n))) :
    ContDiffOn ℝ k (fun p => if p.2 ≤ c then fS p else f p)
      (centreTriangle (c-η) c ∪ bncQuadrant c η) ∧
    EqOn (fun p => if p.2 ≤ c then fS p else f p) fS (centreTriangle (c-η) c) ∧
    EqOn (fun p => if p.2 ≤ c then fS p else f p) f (bncQuadrant c η) := by
  let T := centreTriangle (c-η) c
  let Q := bncQuadrant c η
  let S := centreTriangle (c-η₀) (c+η₀)
  let F := fun p : ℝ × ℝ => if p.2 ≤ c then fS p else f p
  have ht : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle (by linarith)
  have hq : UniqueDiffOn ℝ Q := (Bnc04d.bnc0904_closed_calculus c hη).1
  have hs : UniqueDiffOn ℝ S := uniqueDiffOn_centreTriangle (by linarith)
  have hTS : T ⊆ S := by
    intro p hp
    exact ⟨by linarith [hp.1],hp.2.1,by linarith [hp.2.2]⟩
  have cT : IsClosed T :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have cQ : IsClosed Q := isClosed_Icc.prod isClosed_Icc
  have jets := bnc09RpLoc_seam_jets hη hηη₀ hfn hf hS hl hρ hρη hbase
  have et : EqOn F fS T := by intro p hp; exact ite_eq_left hp.2.2
  have eq : EqOn F f Q := by
    intro p hp
    by_cases hv : p.2 ≤ c
    · have hv' : p.2=c := le_antisymm hv hp.2.1
      have h0 := congrArg (fun M => M (fun i : Fin 0 => i.elim0))
        (jets p.1 hp.1 0 (Nat.zero_le k))
      have hh : f (p.1,c)=fS (p.1,c) := by simpa using h0
      dsimp [F]
      rw [ite_eq_left hv]
      have he : p=(p.1,c) := by ext <;> simp [hv']
      rw [he]
      exact hh.symm
    · exact ite_eq_right hv
  have regt : ContDiffOn ℝ k F T := (hS.mono hTS).congr et
  have regq : ContDiffOn ℝ k F Q := hf.congr eq
  refine ⟨B0ChainA.glue_contDiffOn_union ht hq
    (fun p hp hn => by simpa only [cQ.closure_eq] using hn)
    (fun p hp hn => by simpa only [cT.closure_eq] using hn) k regt regq ?_,et,eq⟩
  intro p hpT hpQ j hj
  have hv : p.2=c := le_antisymm hpT.2.2 hpQ.2.1
  have hJ := jets p.1 hpQ.1 j hj
  have eT := iteratedFDerivWithin_congr (𝕜 := ℝ) et hpT j
  have eQ := iteratedFDerivWithin_congr (𝕜 := ℝ) eq hpQ j
  rw [eT,eQ,iteratedFDerivWithin_subset hTS ht hs
    (hS.of_le (by exact_mod_cast hj)) hpT]
  have he : p=(p.1,c) := by ext <;> simp [hv]
  rw [he]
  exact hJ.symm

end CriticalCollapse.BnChainA
