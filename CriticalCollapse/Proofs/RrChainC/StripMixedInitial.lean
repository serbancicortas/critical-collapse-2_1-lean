module

public import CriticalCollapse.Proofs.LocRi191.Backward
public import CriticalCollapse.Proofs.LocRi191.Quotients

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory DoubleNull Geom LocRi191

/-- Graph node STRIP2-B (BS0): on the already
constructed compact backward-past set, the radius has a uniform
positive lower bound after division by the centre distance. The
quotient extends across the centre by its known outgoing derivative. -/
theorem strip2B_mixedKnownBounds {k : ℕ} {Λ uIn uEnd X2 : ℝ}
    {a : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment k Λ (kM uIn uEnd X2) (dataM uIn uEnd X2)
      centerLine a Ωd rd φd)
    {P0 : Set (ℝ × ℝ)} (hc : IsCompact P0) (hne : P0.Nonempty)
    (hP : IsBPast (kM uIn uEnd X2) P0) (hd : P0 ⊆ d.domain) :
    ∃ c > 0, ∃ M : ℝ, ∀ p ∈ P0, c*(p.2-p.1) ≤ d.radius p ∧ d.lapse p ≤ M := by
  have hr : ContDiffOn ℝ 1 d.radius d.domain :=
    d.solution.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega))
  have hvc := (contDiffOn_partialV (n := 0) hr d.solution.2.1).continuousOn.mono hd
  let F : C(P0,ℝ) := ⟨fun p => partialV d.domain d.radius p,hvc.domRestrict⟩
  obtain ⟨G,hG⟩ := F.exists_restrict_eq hc.isClosed
  have hGe (p : ℝ × ℝ) (hp : p ∈ P0) : G p = partialV d.domain d.radius p :=
    congrArg (fun F : C(P0,ℝ) => F ⟨p,hp⟩) hG
  let H : ℝ × ℝ → ℝ := fun p => ∫ t in 0..1, G (p.1,p.1+(p.2-p.1)*t)
  have hH : Continuous H := by
    have hcont : Continuous (fun q : (ℝ × ℝ) × ℝ => G (q.1.1,q.1.1+(q.1.2-q.1.1)*q.2)) := by
      fun_prop
    have hi := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun p : ℝ × ℝ => fun t : ℝ => G (p.1,p.1+(p.2-p.1)*t))
      (s := Icc (0 : ℝ) 1) hcont isCompact_Icc
    simpa only [H,intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
      integral_Icc_eq_integral_Ioc] using hi
  have hseg (p : ℝ × ℝ) (hp : p ∈ P0) : MapsTo (fun t => (p.1,t)) (Icc p.1 p.2) P0 := by
    intro t ht
    have hpK := hP.1 hp
    exact hP.2 p hp (p.1,t) ⟨hpK.1,hpK.2.1,ht.1,ht.2.trans hpK.2.2.2⟩ ⟨le_rfl,ht.2⟩
  have heq (p : ℝ × ℝ) (hp : p ∈ P0) : d.radius p = (p.2-p.1)*H p := by
    have hle := (hP.1 hp).2.2.1
    have hi := intervalIntegral.smul_integral_comp_add_mul (f := fun y => G (p.1,y))
      (a := (0:ℝ)) (b := (1:ℝ)) (p.2-p.1) p.1
    simp only [mul_zero,add_zero,mul_one,add_sub_cancel,smul_eq_mul] at hi
    change (p.2-p.1)*H p = (∫ t in p.1..p.2, G (p.1,t)) at hi
    rw [hi]
    have he : (∫ t in p.1..p.2, G (p.1,t)) =
        ∫ t in p.1..p.2, partialV d.domain d.radius (p.1,t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hle] at ht
      exact hGe _ (hseg p hp ht)
    have hz := (d.centre (p.1,p.1) ⟨hd (hseg p hp ⟨le_rfl,hle⟩), rfl⟩).1
    rw [he,Gt18p.integral_partialV hle d.solution.2.1 hr (fun _ ht => hd (hseg p hp ht)),hz,sub_zero]
  have hHp (p : ℝ × ℝ) (hp : p ∈ P0) : 0 < H p := by
    rcases ((hP.1 hp).2.2.1).eq_or_lt with hdiag | hlt
    · have hval := (d.centre p ⟨hd hp,hdiag⟩).2.1
      simp [H,← hdiag,hGe p hp,hval,show (p.1,p.1) = p from Prod.ext rfl hdiag]
    · have hrp := d.positive p (hd hp) hlt.ne
      rw [heq p hp] at hrp
      exact (mul_pos_iff.mp hrp).resolve_right (fun h => hlt.not_gt (sub_neg.mp h.1)) |>.2
  obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hne hH.continuousOn
  obtain ⟨q,hq,hmax⟩ := hc.exists_isMaxOn hne (d.solution.2.2.1.continuousOn.mono hd)
  refine ⟨H p,hHp p hp,d.lapse q,fun x hx => ⟨?_,hmax hx⟩⟩
  rw [heq x hx,mul_comm (H p)]
  exact mul_le_mul_of_nonneg_left (hmin hx) (sub_nonneg.mpr (hP.1 hx).2.2.1)

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.10, BS3): the fixed
terminal-scale radius lower bound on the second strip implies the
mixed continuation bound in the global coordinate. -/
theorem strip2B_mixedRadiusLower {uIn uEnd X2 r0 : ℝ} (hr0 : 0 < r0)
    {r : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ kM uIn uEnd X2) (hr : r0 ≤ r p) :
    0 < r0/(max 1 (X2-uIn)) ∧
      (r0/(max 1 (X2-uIn)))*(p.2-p.1) ≤ r p := by
  have hden : 0 < max 1 (X2-uIn) := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨div_pos hr0 hden,?_⟩
  have hgap : p.2-p.1 ≤ X2-uIn := sub_le_sub hp.2.2.2 hp.1
  calc
    _ ≤ (r0/(max 1 (X2-uIn)))*(max 1 (X2-uIn)) :=
      mul_le_mul_of_nonneg_left (hgap.trans (le_max_right _ _)) (div_nonneg hr0.le hden.le)
    _ = r0 := div_mul_cancel₀ r0 hden.ne'
    _ ≤ r p := hr

end CriticalCollapse.RrChainC
