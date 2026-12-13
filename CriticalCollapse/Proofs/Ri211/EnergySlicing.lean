module

public import CriticalCollapse.Proofs.Ri211.EnergyFinite

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull CentreExt LocRi191

/-- Graph node RIA-ES: continuity on a closed centre
triangle supplies integrability of the incoming sliced integral as well as
the outgoing version already provided by RIA-IE. -/
theorem riaEs_incoming_inner_integrable {u v : ℝ} (huv : u ≤ v)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (centreTriangle u v)) :
    IntervalIntegrable (fun t => ∫ s in u..t, f (s,t)) volume u v := by
  let T := centreTriangle u v
  let F : C(T,ℝ) := ⟨fun p => f p,hf.domRestrict⟩
  obtain ⟨H,hH⟩ := F.exists_restrict_eq (riaIe_triangle_compact u v).isClosed
  have he : ∀ p ∈ T, H p = f p := by
    intro p hp
    exact congrArg (fun F : C(T,ℝ) => F ⟨p,hp⟩) hH
  let I := fun t : ℝ => (t-u)*∫ x in (0:ℝ)..1, H (u+(t-u)*x,t)
  have hIc : Continuous I := by
    have hc : Continuous (fun q : ℝ × ℝ => H (u+(q.1-u)*q.2,q.1)) := by fun_prop
    have hi := continuous_parametric_integral_of_continuous (μ := volume)
      (f := fun t : ℝ => fun x : ℝ => H (u+(t-u)*x,t)) (s := Icc (0:ℝ) 1) hc isCompact_Icc
    have hi' : Continuous (fun t : ℝ => ∫ x in (0:ℝ)..1, H (u+(t-u)*x,t)) := by
      simpa only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
        integral_Icc_eq_integral_Ioc] using hi
    exact (continuous_id.sub continuous_const).mul hi'
  have hIe : ∀ t ∈ Icc u v, I t = ∫ s in u..t, f (s,t) := by
    intro t ht
    have hh := intervalIntegral.smul_integral_comp_add_mul (f := fun s => H (s,t))
      (a := (0:ℝ)) (b := (1:ℝ)) (t-u) u
    simp only [mul_zero,add_zero,mul_one,add_sub_cancel,smul_eq_mul] at hh
    change I t = ∫ s in u..t, H (s,t) at hh
    rw [hh]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact he _ ⟨hs.1,hs.2,ht.2⟩
  exact (hIc.continuousOn.congr (fun t ht => (hIe t ht).symm)).intervalIntegrable_of_Icc huv

/-- Graph node RIA-ES: slicing the two quadratic
scalar densities costs at most two triangle widths times the maximal flux.
This is the source cubic-error absorption geometry, with no energy bootstrap. -/
theorem riaEs_density_integral {D : Set (ℝ × ℝ)} {u v B : ℝ} (huv : u ≤ v)
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hsub : centreTriangle u v ⊆ D)
    (hE : ∀ q ∈ centreTriangle u v, energy D f q ≤ B) :
    (∫ s in u..v, ∫ t in s..v,
      ((partialU D f (s,t))^2+(partialV D f (s,t))^2)) ≤ 2*(v-u)*B := by
  let A := fun p => (partialU D f p)^2
  let Bf := fun p => (partialV D f p)^2
  have hA : ContinuousOn A (centreTriangle u v) :=
    ((contDiffOn_partialU (n := 1) hf hD).continuousOn.pow 2).mono hsub
  have hB : ContinuousOn Bf (centreTriangle u v) :=
    ((contDiffOn_partialV (n := 1) hf hD).continuousOn.pow 2).mono hsub
  have hiB := intervalIntegral.integral_mono_on huv (riaIe_inner_integrable huv hB)
    (intervalIntegrable_const (c := B)) (fun s hs => by
      have he := hE (s,v) ⟨hs.1,hs.2,le_rfl⟩
      have hn : 0 ≤ ∫ x in s..v, (partialU D f (x,v))^2 :=
        intervalIntegral.integral_nonneg hs.2 (fun _ _ => sq_nonneg _)
      dsimp only [energy] at he
      dsimp only [Bf]
      linarith only [he,hn])
  have hiA := intervalIntegral.integral_mono_on huv (riaEs_incoming_inner_integrable huv hA)
    (intervalIntegrable_const (c := B)) (fun t ht => by
      have he := hE (u,t) ⟨le_rfl,ht.1,ht.2⟩
      have hn : 0 ≤ ∫ x in u..t, (partialV D f (u,x))^2 :=
        intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
      dsimp only [energy] at he
      dsimp only [A]
      linarith only [he,hn])
  rw [← riaIe_triangle_swap huv hA] at hiA
  have he : (∫ s in u..v, ∫ t in s..v, (A (s,t)+Bf (s,t))) =
      (∫ s in u..v, ∫ t in s..v, A (s,t))+(∫ s in u..v, ∫ t in s..v, Bf (s,t)) := by
    calc
      _ = ∫ s in u..v, ((∫ t in s..v, A (s,t))+(∫ t in s..v, Bf (s,t))) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le huv] at hs
        have hm : MapsTo (fun t => (s,t)) (Icc s v) (centreTriangle u v) := fun t ht => ⟨hs.1,ht.1,ht.2⟩
        exact intervalIntegral.integral_add
          ((hA.comp (by fun_prop) hm).intervalIntegrable_of_Icc hs.2)
          ((hB.comp (by fun_prop) hm).intervalIntegrable_of_Icc hs.2)
      _ = _ := intervalIntegral.integral_add (riaIe_inner_integrable huv hA) (riaIe_inner_integrable huv hB)
  change (∫ s in u..v, ∫ t in s..v, (A (s,t)+Bf (s,t))) ≤ _
  rw [he]
  rw [intervalIntegral.integral_const] at hiA hiB
  simp only [smul_eq_mul] at hiA hiB
  linarith only [hiA,hiB]

end CriticalCollapse.Ri211
