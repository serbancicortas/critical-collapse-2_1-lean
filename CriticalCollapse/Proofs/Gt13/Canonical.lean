module

public import CriticalCollapse.Proofs.Gt13.Representation
public import CriticalCollapse.Proofs.Gt13.Regularity
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates

/-!
# GT-13: the centre representation is a regular flat solution

Source:. This connects the landed FL-A radial
equation to the frozen null partials used in the uniqueness theorem.
-/

@[expose] public section

namespace CriticalCollapse.Gt13

open Set Filter Topology
open CriticalCollapse.Flat CriticalCollapse.DoubleNull CriticalCollapse.CentreExt

/-- Graph node GT-13(a): unrestricted null
partials agree with the ordinary derivatives of coordinate sections. -/
theorem gt13_partial_sections {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    partialU univ f p = deriv (fun x => f (x, p.2)) p.1 ∧
    partialV univ f p = deriv (fun x => f (p.1, x)) p.2 := by
  constructor
  · have hl : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hd := hf.hasFDerivAt.comp_hasDerivAt p.1 hl
    simpa only [partialU, fderivWithin_univ, Function.comp_def] using hd.deriv.symm
  · have hl : HasDerivAt (fun x : ℝ => (p.1, x)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hd := hf.hasFDerivAt.comp_hasDerivAt p.2 hl
    simpa only [partialV, fderivWithin_univ, Function.comp_def] using hd.deriv.symm

/-- Graph node GT-13(a): FL-A's radial
wave equation, expressed with the frozen partials in (rho,t) coordinates. -/
theorem gt13_radial_wave {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (q : ℝ × ℝ) (hq : 0 < q.1) :
    let H := fun p : ℝ × ℝ => flatA F p.2 p.1
    partialU univ (partialU univ H) q + q.1⁻¹ * partialU univ H q -
      partialV univ (partialV univ H) q = 0 := by
  let H := fun p : ℝ × ℝ => flatA F p.2 p.1
  have hH : ContDiff ℝ 2 H := (flA_C2 hF).comp (contDiff_snd.prodMk contDiff_fst)
  have hU : Differentiable ℝ (partialU univ H) := by
    have h := contDiffOn_partialU (n := 1) hH.contDiffOn uniqueDiffOn_univ
    exact (contDiffOn_univ.mp h).differentiable (by norm_num)
  have hV : Differentiable ℝ (partialV univ H) := by
    have h := contDiffOn_partialV (n := 1) hH.contDiffOn uniqueDiffOn_univ
    exact (contDiffOn_univ.mp h).differentiable (by norm_num)
  have hfirstU : ∀ p, partialU univ H p = deriv (fun r => flatA F p.2 r) p.1 :=
    fun p => (gt13_partial_sections (hH.differentiable (by norm_num) p)).1
  have hfirstV : ∀ p, partialV univ H p = deriv (fun t => flatA F t p.1) p.2 :=
    fun p => (gt13_partial_sections (hH.differentiable (by norm_num) p)).2
  have hsecondU : partialU univ (partialU univ H) q =
      deriv (fun r => deriv (fun r' => flatA F q.2 r') r) q.1 := by
    rw [(gt13_partial_sections (hU q)).1]
    have he : (fun r => partialU univ H (r, q.2)) =
        (fun r => deriv (fun r' => flatA F q.2 r') r) :=
      funext (fun r => hfirstU (r, q.2))
    rw [he]
  have hsecondV : partialV univ (partialV univ H) q =
      deriv (fun t => deriv (fun t' => flatA F t' q.1) t) q.2 := by
    rw [(gt13_partial_sections (hV q)).2]
    have he : (fun t => partialV univ H (q.1, t)) =
        (fun t => deriv (fun t' => flatA F t' q.1) t) :=
      funext (fun t => hfirstV (q.1, t))
    rw [he]
  change partialU univ (partialU univ H) q + q.1⁻¹ * partialU univ H q -
    partialV univ (partialV univ H) q = 0
  rw [hsecondU, hsecondV, hfirstU q]
  exact flA_L0 hF q.2 q.1 hq

/-- Graph node GT-13(a): the centre
representation solves the prescribed flat equation in null coordinates. -/
theorem gt13_centreField_wave {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {p : ℝ × ℝ} (hp : p.1 < p.2) : degWaveOp univ flatRadius (centreField F) p = 0 := by
  have hφ : ContDiff ℝ 2 (centreField F) := (gt13_centreRepresentation hF).2.1
  have he : pullbackRhoT (centreField F) = fun q : ℝ × ℝ => flatA F q.2 q.1 := by
    funext q
    dsimp [pullbackRhoT, centreField, rhoTInv]
    congr 1 <;> ring
  have hdom : rhoTDomain (univ : Set (ℝ × ℝ)) = univ := by ext; simp [rhoTDomain]
  let q := rhoTMap p
  have hq : q ∈ rhoTDomain (univ : Set (ℝ × ℝ)) := by rw [hdom]; trivial
  have hin : rhoTInv q ∈ closure (interior (univ : Set (ℝ × ℝ))) := by simp
  have hs := waveOp_pullbackRhoT uniqueDiffOn_univ hφ.contDiffOn hq hin
  have hf := partialU_pullbackRhoT
    (uniqueDiffOn_rhoTDomain uniqueDiffOn_univ q hq)
    (hφ.differentiable (by norm_num) (rhoTInv q)).differentiableWithinAt
  rw [hdom, he] at hs hf
  have hback : rhoTInv q = p := rhoTInv_rhoTMap p
  rw [hback] at hs hf
  have hqr : 0 < q.1 := by dsimp [q, rhoTMap]; linarith
  have hL := gt13_radial_wave hF q hqr
  dsimp only at hL
  rw [add_sub_right_comm, hs, hf] at hL
  have hρ : q.1 ≠ 0 := hqr.ne'
  have hr : flatRadius p = q.1 := rfl
  unfold degWaveOp
  rw [(gt13_radius_partials (uniqueDiffOn_univ p (mem_univ p))).1,
    (gt13_radius_partials (uniqueDiffOn_univ p (mem_univ p))).2, hr]
  field_simp [hρ] at hL
  linear_combination -hL / 2

/-- Graph node GT-13(a,c): on an open set,
the frozen wave operator agrees with the unrestricted one. -/
theorem gt13_waveOp_open {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (r φ : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ D) :
    degWaveOp D r φ p = degWaveOp univ r φ p := by
  have hn := hD.mem_nhds hp
  have he : EqOn (partialV D φ) (partialV univ φ) D := by
    intro q hq
    simp only [partialV, fderivWithin_of_mem_nhds (hD.mem_nhds hq), fderivWithin_univ]
  unfold degWaveOp
  rw [partialU_congr he hp]
  simp only [partialU, partialV, fderivWithin_of_mem_nhds hn, fderivWithin_univ]

/-- Graph node GT-13(a,c): the represented
field belongs to the minimal regular flat-solution carrier, with no additional
centre condition or source hypothesis. -/
theorem gt13_centreField_regular {ℓ : ℝ} {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    RegularFlatSolution ℓ (centreField F) := by
  have hφ := (gt13_centreRepresentation hF).2.1
  refine ⟨(hφ.of_le (by norm_num)).contDiffOn, hφ.contDiffOn, ?_⟩
  intro p hp
  rw [gt13_waveOp_open (gt13_interior_geometry ℓ).1 flatRadius (centreField F) hp]
  exact gt13_centreField_wave hF hp.2.1

end CriticalCollapse.Gt13
