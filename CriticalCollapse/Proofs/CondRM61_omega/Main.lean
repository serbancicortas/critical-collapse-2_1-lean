module

public import CriticalCollapse.Proofs.Skel.BD_GBAR
public import CriticalCollapse.Proofs.Skel.BD_NPHI
public import CriticalCollapse.Proofs.Skel.RM61_omega
public import CriticalCollapse.Proofs.CondRM61_omega.Estimate

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem DoubleNull

set_option autoImplicit false

/-- The two logarithmic consequences that hold independently of the radius
data at the corner. -/
theorem rm61omega_logWeightAndCancellation {u b η ε Cω a : ℝ} (hu : u < 0)
    (hb : b < 0) (hu1 : |u| ≤ 1) (hη : 0 < η) (hε : 0 ≤ ε) (hCω : 0 ≤ Cω) :
    Cω * ε * (1 + Real.log (1 / |u|)) ≤
      (Cω * (1 + (Real.exp 1 * η)⁻¹)) * ε * |u| ^ (-η) ∧
    a * Real.log |b| + a * Real.log (|u| / |b|) = a * Real.log |u| := by
  have huAbs := abs_pos.mpr hu.ne
  refine ⟨rm61omega_logWeight huAbs hu1 hη hε hCω, ?_⟩
  rw [Real.log_div huAbs.ne' (abs_pos.mpr hb.ne).ne']
  ring

/-- Integrate Ray u from the matched corner using the two zero-edge
comparison estimates supplied by the RM61-omega interface. -/
theorem RM61_omega_of_skel (h_BD_GBAR : Skel.BD_GBAR) (h_BD_NPHI : Skel.BD_NPHI) :
    Skel.RM61_omega := by
  -- The target takes the zero-edge rows from both predecessors as premises.
  clear h_BD_GBAR h_BD_NPHI
  intro n hn Λ _hΛ
  dsimp only
  intro Cbg _hCbg CBD hCBD
  let A := max 4 Cbg
  have hA : 4 ≤ A := le_max_left _ _
  have hbg : Cbg ≤ A := le_max_right _ _
  have hgap := (b0Par_two_sub_alpha n hn).2
  have hc : |b0c n| ≤ 1 := by
    rw [abs_of_pos (b0Par_c_pos n hn)]
    nlinarith only [(b0Par_c_sq_mem n hn).1.2, sq_nonneg (b0c n - 1)]
  obtain ⟨U, hU, hU1, E, hE, hE1, Cω, hCω, hRay⟩ :=
    rm61omega_uniformSourceRows hA hCBD.le hc
      (by linarith only [hgap.2] : 0 ≤ b0alpha n)
      (by linarith only [hgap.1] : b0alpha n < 2)
      (by linarith only [hgap.2, sq_nonneg (b0c n)] : 2 - b0alpha n ≤ b0c n ^ 2 + 1)
  refine ⟨Cω, hCω, ?_⟩
  intro η hη
  have hη0 := hη.1
  refine ⟨Cω * (1 + (Real.exp 1 * η)⁻¹), by positivity, U, hU, hU1, E, hE, hE1, ?_⟩
  intro uIn huIn V₀ _hV₀ Ω r φ hs _hCenter ε hε Dε Ωε rε φε
    hsε hEdge hRows hGbar hScalar hrCorner hΩCorner u hu
  have hb := uEps_neg hε.1
  have hu0 := hu.2.trans_lt hb
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_neg hu0]
    linarith only [hu.1, huIn.1, hU1]
  refine ⟨?_, rm61omega_logWeightAndCancellation hu0 hb hu1 hη0 hε.1.le hCω.le⟩
  apply hRay η hη0.le (by linarith only [hη.2, hgap.2]) hη.2
    Λ uIn (uEps ε) ε (b0P n uIn V₀) Dε Ω r φ Ωε rε φε
    huIn.1 (hu.1.trans hu.2) hb hε.1.le (hε.2.le.trans (min_le_left _ _))
    hs hsε (fun x hx => (hEdge x hx).1) (fun x hx => (hEdge x hx).2)
    _ _ hScalar hrCorner hΩCorner u hu
  · intro x hx
    obtain ⟨hr, hd, hφ⟩ := hRows x hx
    have hscale (p : ℝ) : Cbg * |x| ^ p ≤ A * |x| ^ p :=
      mul_le_mul_of_nonneg_right hbg (Real.rpow_nonneg (abs_nonneg _) _)
    rw [show -partialU (b0P n uIn V₀) r (x, 0) - 1 / 2 =
        -(partialU (b0P n uIn V₀) r (x, 0) + 1 / 2) by ring, abs_neg]
    exact ⟨hr.trans (hscale _), hd.trans (hscale _), hφ.trans (hscale _)⟩
  · intro x hx
    have hg := hGbar x hx
    let d := partialU Dε rε (x, 0) - partialU (b0P n uIn V₀) r (x, 0)
    have heq : Gt36.bondiGammabar Dε rε (x, 0) - Gt36.bondiGammabar (b0P n uIn V₀) r (x, 0) =
        -2 * d := by unfold Gt36.bondiGammabar d; ring
    rw [heq, abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at hg
    change |d| ≤ _
    linarith only [hg, abs_nonneg d]

end CriticalCollapse.Cond
