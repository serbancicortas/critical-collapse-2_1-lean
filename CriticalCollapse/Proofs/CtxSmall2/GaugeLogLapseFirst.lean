module

public import CriticalCollapse.Proofs.CtxSmall2.GaugeLogJet

@[expose] public section

namespace CriticalCollapse.CtxSmall2

open Set DoubleNull Loc4b

/-- Graph node CTX-PERS#step0,
first log-lapse transport: a diagonal pullback and its two one-variable
log-slope corrections have bounded first within-domain partials. -/
theorem ctxPersStep0_logLapseFirst_of_transport
    {D E : Set (ℝ × ℝ)} {I : Set ℝ}
    {g ell : ℝ → ℝ} {ω ωb : ℝ × ℝ → ℝ} {K G B : ℝ}
    (hE : UniqueDiffOn ℝ E)
    (hcoord : ∀ p ∈ E, p.1 ∈ I ∧ p.2 ∈ I)
    (hmap : MapsTo (fun p : ℝ × ℝ => (g p.1,g p.2)) E D)
    (hg : ContDiffOn ℝ 1 g I) (hell : ContDiffOn ℝ 1 ell I)
    (hω : ContDiffOn ℝ 1 ω D)
    (heq : EqOn ωb (fun p => ω (g p.1,g p.2) + ell p.1 + ell p.2) E)
    (hK : 0 ≤ K) (_hG : 0 ≤ G) (hB : 0 ≤ B)
    (hg1 : ∀ y ∈ I, |derivWithin g I y| ≤ K/2)
    (hell1 : ∀ y ∈ I, |derivWithin ell I y| ≤ B)
    (hω1 : ∀ b : Bool, ∀ q ∈ D, |pd D b ω q| ≤ G)
    (b : Bool) {p : ℝ × ℝ} (hp : p ∈ E) :
    |pd E b ωb p| ≤ K*G/2 + 2*B := by
  have hdiag : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => (g q.1,g q.2)) E :=
    (hg.comp contDiffOn_fst (fun q hq => (hcoord q hq).1)).prodMk
      (hg.comp contDiffOn_snd (fun q hq => (hcoord q hq).2))
  have hcomp : ContDiffOn ℝ 1 (fun q => ω (g q.1,g q.2)) E := hω.comp hdiag hmap
  have hLu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => ell q.1) E :=
    hell.comp contDiffOn_fst (fun q hq => (hcoord q hq).1)
  have hLv : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => ell q.2) E :=
    hell.comp contDiffOn_snd (fun q hq => (hcoord q hq).2)
  have hadd1 := GC3.pd_add hE (hcomp.differentiableOn (by norm_num))
    (hLu.differentiableOn (by norm_num)) b hp
  have hadd2 := GC3.pd_add hE ((hcomp.add hLu).differentiableOn (by norm_num))
    (hLv.differentiableOn (by norm_num)) b hp
  have hchain := ctxPersStep0_local_pd_pullback hE hcoord hmap
    (hg.differentiableOn (by norm_num)) (hω.differentiableOn (by norm_num)) b hp
  have hU := ctxPersStep0_local_pd_lift hE hcoord
    (hell.differentiableOn (by norm_num)) b true hp
  have hV := ctxPersStep0_local_pd_lift hE hcoord
    (hell.differentiableOn (by norm_num)) b false hp
  have hU' : pd E b (fun q => ell q.1) p =
      if b = true then derivWithin ell I p.1 else 0 := by
    simpa only [nullCoord,ite_true] using hU
  have hV' : pd E b (fun q => ell q.2) p =
      if b = false then derivWithin ell I p.2 else 0 := by
    simpa [nullCoord] using hV
  have he : pd E b ωb p =
      derivWithin g I (nullCoord b p) * pd D b ω (g p.1,g p.2) +
      (if b = true then derivWithin ell I p.1 else 0) +
      (if b = false then derivWithin ell I p.2 else 0) := by
    rw [GC3.pd_congr heq b hp]
    change pd E b (((fun q => ω (g q.1,g q.2)) + (fun q => ell q.1)) +
      (fun q => ell q.2)) p = _
    have hsumEq : ((fun q : ℝ × ℝ => ω (g q.1,g q.2)) + (fun q : ℝ × ℝ => ell q.1)) =
        (fun q : ℝ × ℝ => ω (g q.1,g q.2) + ell q.1) := rfl
    rw [hsumEq,hadd2,← hsumEq]
    simp only [Pi.add_apply]
    rw [hadd1]
    simp only [Pi.add_apply]
    rw [hchain,hU',hV']
  rw [he]
  have hbI : nullCoord b p ∈ I := by
    cases b
    · simpa [nullCoord] using (hcoord p hp).2
    · simpa [nullCoord] using (hcoord p hp).1
  have hfirst : |derivWithin g I (nullCoord b p) * pd D b ω (g p.1,g p.2)| ≤
      (K/2)*G := by
    rw [abs_mul]
    exact mul_le_mul (hg1 _ hbI) (hω1 b _ (hmap hp)) (abs_nonneg _) (by positivity)
  have hsecond : |if b = true then derivWithin ell I p.1 else 0| ≤ B := by
    by_cases hbt : b = true
    · simpa [hbt] using hell1 _ (hcoord p hp).1
    · simp [hbt]
      exact hB
  have hthird : |if b = false then derivWithin ell I p.2 else 0| ≤ B := by
    by_cases hbf : b = false
    · simpa [hbf] using hell1 _ (hcoord p hp).2
    · simp [hbf]
      exact hB
  let A := derivWithin g I (nullCoord b p) * pd D b ω (g p.1,g p.2)
  let B₁ := if b = true then derivWithin ell I p.1 else 0
  let C := if b = false then derivWithin ell I p.2 else 0
  change |(A+B₁)+C| ≤ K*G/2+2*B
  have hh := abs_add_le (A+B₁) C
  have hh2 := abs_add_le A B₁
  dsimp [A,B₁,C] at hh hh2
  nlinarith

end CriticalCollapse.CtxSmall2
