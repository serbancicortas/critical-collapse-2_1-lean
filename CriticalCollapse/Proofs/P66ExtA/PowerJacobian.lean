module

public import CriticalCollapse.Proofs.P66ExtA.PowerCoordinate
public import CriticalCollapse.Proofs.P66ExtA.JacobianRange

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Filter Topology

/-- Graph node P66-JAC (P66-CLOSE §2.2 J0–J4/W): all quantitative
Jacobian and width conclusions for the actual source power-integral
coordinate. Background gamma regularity and positive-side numerical rows
are the only analytic inputs. All inverse derivatives are taken on the
full interval across zero, including its endpoints. -/
theorem powerCoordinate_jacobian {a b ε q U A : ℝ}
    (ha : a ≤ 0) (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hA : 1 ≤ A)
    (hU : U = (2 : ℝ)^(-1/ε)) {γ : ℝ → ℝ}
    (hγ : ContDiffOn ℝ 3 γ (Icc a b)) (hγpos : ∀ v ∈ Icc a b, 0 < γ v)
    (hBase : ∀ v ∈ Icc 0 b,
      (2/A^2)*U^(q+2) ≤ 2*U^q/γ v ∧ 2*U^q/γ v ≤ (2*A^2)*U^(q+2))
    (hLog : ∀ v ∈ Icc 0 b,
      |derivWithin (fun v => Real.log (γ v)) (Icc a b) v| ≤ 2*A^2*U^(q+1) ∧
      |iteratedDerivWithin 2 (fun v => Real.log (γ v)) (Icc a b) v| ≤
        3*A^4*U^(2*(q+1))) :
    let S := Icc a b
    let s := ε*(2-ε)
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*U^q/γ t)^s
    let J := Icc (F a) (F b)
    let V := Function.invFunOn F S
    let l := fun v => Real.log (γ v)
    let κ := 128*A^2
    ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V J ∧
      (κ⁻¹*b ≤ F b ∧ F b ≤ κ*b) ∧
      MapsTo V (Icc 0 (F b)) (Icc 0 b) ∧
      ∀ w ∈ Icc 0 (F b),
        κ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ derivWithin V J w ∧ derivWithin V J w ≤ κ ∧
        iteratedDerivWithin 2 V J w = s*(derivWithin V J w)^2*derivWithin l S (V w) ∧
        |iteratedDerivWithin 2 V J w| ≤ 4*ε*κ^2*A^2*U^(q+1) ∧
        iteratedDerivWithin 3 V J w = s*(derivWithin V J w)^3*
          (2*s*(derivWithin l S (V w))^2+iteratedDerivWithin 2 l S (V w)) ∧
        |iteratedDerivWithin 3 V J w| ≤ 22*ε*κ^3*A^4*U^(2*(q+1)) := by
  have hA0 : 0 < A := by linarith
  have hU0 : 0 < U := by rw [hU]; positivity
  have hk : 0 < 2*U^q := by positivity
  let s := ε*(2-ε)
  let S := Icc a b
  let F := fun v => ∫ t in (0 : ℝ)..v, (2*U^q/γ t)^s
  let J := Icc (F a) (F b)
  let V := Function.invFunOn F S
  let l := fun v => Real.log (γ v)
  let κ := 128*A^2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨hF0,hFab,hImage,hF,hmap,hleft,hright,hV,hdF,hdV,hFirst⟩ :=
    powerCoordinate_chart ha hb hk hγ hγpos (s := s)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (ha.trans_lt hb)
  have hmono : StrictMonoOn F S := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hF.continuousOn
    intro v hv
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv), hdF v (interior_subset hv)]
    exact Real.rpow_pos_of_pos (div_pos hk (hγpos v (interior_subset hv))) s
  have hFa0 : F a ≤ 0 := by
    rw [← hF0]
    exact hmono.monotoneOn (left_mem_Icc.mpr (ha.trans hb.le)) ⟨ha,hb.le⟩ ha
  have hInto (w : ℝ) (hw : w ∈ Icc 0 (F b)) : w ∈ J := ⟨hFa0.trans hw.1,hw.2⟩
  have hVmap : MapsTo V (Icc 0 (F b)) (Icc 0 b) := by
    intro w hw
    have hfull := hmap (hInto w hw)
    refine ⟨?_,hfull.2⟩
    by_contra hc
    have hh := hmono hfull ⟨ha,hb.le⟩ (lt_of_not_ge hc)
    change F (V w) < F 0 at hh
    have he : F (V w) = w := hright (hInto w hw)
    rw [he, show F 0 = 0 from hF0] at hh
    exact (not_lt_of_ge hw.1) hh
  have hJBound (v : ℝ) (hv : v ∈ Icc 0 b) :
      κ⁻¹ ≤ 2/A^2 ∧ 2/A^2 ≤ (2*U^q/γ v)^(-s) ∧ (2*U^q/γ v)^(-s) ≤ κ :=
    inverseJacobian_range hε hε1 hq hq1 hA hU (hBase v hv).1 (hBase v hv).2
  have hForward (v : ℝ) (hv : v ∈ Icc 0 b) :
      κ⁻¹ ≤ (2*U^q/γ v)^s ∧ (2*U^q/γ v)^s ≤ κ := by
    have hpos := div_pos hk (hγpos v ⟨ha.trans hv.1,hv.2⟩)
    have hpow := Real.rpow_pos_of_pos hpos (-s)
    have hbds := hJBound v hv
    have hlo := (inv_le_inv₀ hκ hpow).mpr hbds.2.2
    have hhi := (inv_le_inv₀ hpow (inv_pos.mpr hκ)).mpr (hbds.1.trans hbds.2.1)
    rw [← Real.rpow_neg hpos.le, neg_neg] at hlo hhi
    simpa only [inv_inv] using And.intro hlo hhi
  have hFC : ContinuousOn (fun v => (2*U^q/γ v)^s) (Icc 0 b) := by
    exact ((contDiffOn_const.div hγ (fun v hv => (hγpos v hv).ne')).rpow_const_of_ne
      (fun v hv => (div_pos hk (hγpos v hv)).ne')).continuousOn.mono
        (Icc_subset_Icc ha le_rfl)
  have hWidth := integralCoordinate_width hb.le hκ hFC hForward
  have hIds := powerCoordinate_higher ha hb hk hγ hγpos (s := s)
  dsimp only
  refine ⟨hF,hV,hWidth,hVmap,?_⟩
  intro w hw
  have hW := hInto w hw
  have hv := hVmap hw
  have hbds := hJBound (V w) hv
  rw [← hdV w hW] at hbds
  obtain ⟨hl,hj,hu⟩ := hbds
  obtain ⟨hid2,hid3⟩ := hIds w hW
  have hJabs : |derivWithin V J w| ≤ κ := by
    rw [abs_of_nonneg ((by positivity : 0 < 2/A^2).le.trans hj)]
    exact hu
  have hlog := hLog (V w) hv
  have hs : 0 ≤ s := mul_nonneg hε.le (by linarith)
  have hs2 : s ≤ 2*ε := by dsimp [s]; nlinarith [sq_nonneg ε]
  refine ⟨hl,hj,hu,hid2,?_,hid3,?_⟩
  · rw [hid2]
    simp only [abs_mul, abs_pow, abs_of_nonneg hs]
    calc
      _ ≤ (2*ε)*κ^2*(2*A^2*U^(q+1)) := by
        gcongr
        exact hlog.1
      _ = _ := by ring
  · have hPow : U^(2*(q+1)) = (U^(q+1))^2 := by
      rw [mul_comm (2 : ℝ) (q+1), Real.rpow_mul hU0.le, Real.rpow_two]
    rw [hid3, hPow]
    exact jacobianThird_bound hε.le hε1 hκ.le hA0.le
      (Real.rpow_nonneg hU0.le _) hJabs hlog.1
      (by simpa only [hPow] using hlog.2)

end CriticalCollapse.P66ExtA
