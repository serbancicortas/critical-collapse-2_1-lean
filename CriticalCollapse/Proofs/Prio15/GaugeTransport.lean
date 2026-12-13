module

public import CriticalCollapse.Proofs.Prio15.GaugeGeometry
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.MiscBGA.Gauge

@[expose] public section

namespace CriticalCollapse.Prio15
open Set Filter Topology B0 Elem DoubleNull
open scoped ContDiff

/-- Analytic helper for Graph node GT-35:
smoothness of h on the half-open source interval follows from the smooth
paper-chart radius and the actual chart identity, without imposing C-infinity
regularity on H across V=0. -/
theorem gt35_negativeCoordinate_smooth {n : ℕ} {a : ℝ}
    {rOld rV : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ ∞ rOld (b0D a))
    (hchart : ∀ s ∈ Ico a 0, rV (a, b0VGamma n s) = rOld (a, s)) :
    ContDiffOn ℝ ∞ (fun s => 2 * rV (a, b0VGamma n s)) (Ico a 0) := by
  have hp : ContDiffOn ℝ ∞ (fun s : ℝ => (a, s)) (Ico a 0) := by fun_prop
  have hm : MapsTo (fun s : ℝ => (a, s)) (Ico a 0) (b0D a) :=
    fun s hs => ⟨le_rfl, hs.1, hs.2⟩
  have h : ContDiffOn ℝ ∞ (fun s => 2 * rOld (a, s)) (Ico a 0) :=
    contDiffOn_const.mul (hr.comp hp hm)
  apply h.congr
  intro s hs
  rw [hchart s hs]

/-- Analytic helper for Graph node GT-35:
the actual mixed-chart fields transport to a C3 solution on the whole
truncated model triangle. The cone positivity and vertex value remain
explicit helper inputs, not a replacement contract for either proposition. -/
theorem gt35_solutionTransport {n : ℕ} (hn : 4 ≤ n) {a b Λ : ℝ}
    (ha : a < 0) (hb : 0 < b) {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n a b) Ω r φ)
    (hpos : ∀ V ∈ Icc (b0VGamma n a) b, 0 < partialV (b0P n a b) r (a, V))
    (hvertex : r (a, b0VGamma n a) = 0) :
    let J := Icc (b0VGamma n a) b
    let H : ℝ → ℝ := fun V => 2 * r (a, V)
    let f : ℝ → ℝ := fun s => H (b0VGamma n s)
    let fi := Function.invFunOn f (Ico a 0)
    let Hi := Function.invFunOn H J
    let R := r (a, b)
    let t0 := H 0
    let D0 := {p ∈ domainOfDependence R | p.1 < t0}
    let rm : ℝ × ℝ → ℝ := fun p => r (fi p.1, Hi p.2)
    let φm : ℝ × ℝ → ℝ := fun p => φ (fi p.1, Hi p.2)
    let Ωm : ℝ × ℝ → ℝ := fun p => Ω (fi p.1, Hi p.2) /
      (derivWithin f (Ico a 0) (fi p.1) * derivWithin H J (Hi p.2))
    ContDiffOn ℝ 4 H J ∧
    (∀ V ∈ J, derivWithin H J V = 2 * partialV (b0P n a b) r (a, V) ∧
      0 < derivWithin H J V) ∧
    IsIncrDiffeoOn 4 H Hi J (Icc 0 (2 * R)) ∧
    IsIncrDiffeoOn 4 f fi (Ico a 0) (Ico 0 t0) ∧
    0 < t0 ∧ t0 < 2 * R ∧
    (fun q : ℝ × ℝ => (f q.1, H q.2)) '' b0P n a b = D0 ∧
    IsDoubleNullSolution 3 Λ D0 Ωm rm φm ∧
    (∀ q ∈ b0P n a b,
      rm (f q.1, H q.2) = r q ∧ φm (f q.1, H q.2) = φ q ∧
      Ωm (f q.1, H q.2) = Ω q /
        (derivWithin f (Ico a 0) q.1 * derivWithin H J q.2)) ∧
    (∀ v ∈ Icc 0 (2 * R), rm (0, v) = v / 2) ∧
    Tendsto (derivWithin f (Ico a 0)) (𝓝[<] 0) atTop := by
  intro J H f fi Hi R t0 D0 rm φm Ωm
  have hr : ContDiffOn ℝ 4 r (b0P n a b) := hsol.2.2.2.1
  obtain ⟨hH, hdH⟩ := MiscBGA.gt35_coneRegularity ha hb hr
  change ContDiffOn ℝ 4 H J at hH
  change ∀ V ∈ J, derivWithin H J V = 2 * partialV (b0P n a b) r (a, V) at hdH
  have hHp : ∀ V ∈ J, 0 < derivWithin H J V := by
    intro V hV
    rw [hdH V hV]
    exact mul_pos (by norm_num) (hpos V hV)
  have hHz : H (b0VGamma n a) = 0 := by simp only [H, hvertex, mul_zero]
  obtain ⟨dH, df, ht0, htb⟩ := gt35_coordinateDiffeomorphisms hn ha hb hH hHp hHz
  change IsIncrDiffeoOn 4 H Hi J (Icc 0 (2 * R)) at dH
  change IsIncrDiffeoOn 4 f fi (Ico a 0) (Ico 0 t0) at df
  have hdom : (fun q : ℝ × ℝ => (f q.1, H q.2)) '' b0P n a b = D0 := by
    have hR : H b / 2 = R := by dsimp [H, R]; ring
    simpa only [hR] using gt35_modelDomain hn ha hb hH hHp hHz
  have hmaps := gt35_centreChart_mapsTo (n := n) (a := a) (by omega) hb.le
  have hsub : b0P n a b ⊆ Ico a 0 ×ˢ J := by
    intro q hq
    exact ⟨⟨hq.1, hq.2.1⟩,
      (hmaps ⟨hq.1, hq.2.1⟩).1.trans hq.2.2.1, hq.2.2.2⟩
  have hvalues : ∀ q ∈ b0P n a b,
      rm (f q.1, H q.2) = r q ∧ φm (f q.1, H q.2) = φ q ∧
      Ωm (f q.1, H q.2) = Ω q /
        (derivWithin f (Ico a 0) q.1 * derivWithin H J q.2) := by
    intro q hq
    have hfq := df.leftInvOn (hsub hq).1
    have hHq := dH.leftInvOn (hsub hq).2
    dsimp only [rm, φm, Ωm, Prod.fst, Prod.snd]
    rw [hfq, hHq]
    exact ⟨rfl, rfl, rfl⟩
  have hmSol := (gt32_nullReparamCovariance (k := 3) df dH hsub hdom.symm
    (fun q hq => (hvalues q hq).1) (fun q hq => (hvalues q hq).2.1)
    (fun q hq => (hvalues q hq).2.2)).1.mpr hsol
  refine ⟨hH, (fun V hV => ⟨hdH V hV, hHp V hV⟩), dH, df, ht0, htb,
    hdom, hmSol, hvalues, ?_, gt35_negativeDerivative_atTop hn ha hb hH
      (hHp 0 ⟨(b0Vchart_neg ha).le, hb.le⟩)⟩
  intro v hv
  have hfa : f a = 0 := hHz
  have hfia : fi 0 = a := by
    rw [← hfa]
    exact df.leftInvOn ⟨le_rfl, ha⟩
  have hHi := dH.rightInvOn hv
  change r (fi 0, Hi v) = v / 2
  rw [hfia]
  change 2 * r (a, Hi v) = v at hHi
  linarith

end CriticalCollapse.Prio15
