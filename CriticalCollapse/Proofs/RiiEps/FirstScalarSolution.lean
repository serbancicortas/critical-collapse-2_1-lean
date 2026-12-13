module

public import CriticalCollapse.Proofs.RiiEps.FirstScalarContraction
public import CriticalCollapse.Proofs.RiiEps.FirstScalarSourceBounds
public import CriticalCollapse.Proofs.RiiEps.BootstrapCoefficients
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): removal of the
square-root radius weight using the primitive geometric lower bound.
This also applies on the outgoing seam t=0. -/
theorem first_scalar_unweight {U R z Z : ℝ} (hU : 0 < U)
    (hR : U/4 ≤ R) (hz : |Real.sqrt R*z| ≤ Z) :
    |z| ≤ 2*U^(-(1/2) : ℝ)*Z := by
  have hr : 0 < R := (by positivity : 0 < U/4).trans_le hR
  have hs := Real.sqrt_pos.mpr hr
  have hZ : 0 ≤ Z := (abs_nonneg _).trans hz
  have hroot := RiiOwnerB.inverse_sqrt_radius_le hU hR
  have hi : (Real.sqrt R)⁻¹ ≤ 2*U^(-(1/2) : ℝ) := by
    have he : (Real.sqrt R)⁻¹ = 2*(1/(2*Real.sqrt R)) := by field_simp
    rw [he]
    linarith only [hroot]
  have hh := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hs.le)
  rw [abs_mul,abs_of_pos hs] at hh
  have he : (Real.sqrt R)⁻¹*(Real.sqrt R*|z|) = |z| := by field_simp
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hi hZ)

/-- Graph node STRIP2-G, G1/S1 analytic source argument
(STRIP2-CLOSE section 4.2). A single cone threshold is chosen before
all strip endpoints and fields. The actual frozen scalar wave equation,
first-order geometric coefficients and the two edge data bounds imply
both printed first-order scalar weights throughout the closed strip.
Neither scalar bound, a finite-supremum inequality nor a transport
estimate is assumed. This helper does not claim the complete G0--G4/REG
node or its unproved full predecessor adapters. A is standing throughout. -/
theorem first_scalar_uniform_solution_bounds (a n A B K : ℝ)
    (ha : 0 ≤ a) (hn : 1 ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ C > 0,
      ∀ T Umax W L : ℝ, 0 < T → T < Umax → Umax ≤ U0 → 0 < W → W ≤ 1 →
      W^n ≤ K*T^((a+2)/2) →
      ∀ Omega2 r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 L (strip (-Umax) (-T) (-W)) Omega2 r phi →
      (∀ p ∈ strip (-Umax) (-T) (-W),
        |p.1|/4 ≤ r p ∧
        |partialV (strip (-Umax) (-T) (-W)) r p| ≤
          B*(|p.1|^(a+2)+|p.2|^(2*n-1)) ∧
        |partialU (strip (-Umax) (-T) (-W)) r p| ≤ B) →
      (∀ t ∈ Icc 0 W,
        |Real.sqrt (r (-T,-t))*partialV (strip (-Umax) (-T) (-W)) phi (-T,-t)| ≤
          A*(T^(a+3/2)+t^(n-1))) →
      (∀ U ∈ Icc T Umax,
        |Real.sqrt (r (-U,-W))*partialU (strip (-Umax) (-T) (-W)) phi (-U,-W)| ≤
          A*U^(-(1/2) : ℝ)) →
      ∀ p ∈ strip (-Umax) (-T) (-W),
        |partialV (strip (-Umax) (-T) (-W)) phi p| ≤
          C*(|p.1|^(a+1)+|p.2|^(n-1)*|p.1|^(-(1/2) : ℝ)) ∧
        |partialU (strip (-Umax) (-T) (-W)) phi p| ≤ C*|p.1|^(-(1 : ℝ)) := by
  let F := A*(1+(2*B)*(1+2*K))
  let G := A+4*B*A*(1+(2*B)*(1+2*K))*(1+K)
  let C := 1+4*F+2*G
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCF : 4*F ≤ C := by dsimp [C]; linarith
  have hCG : 2*G ≤ C := by dsimp [C]; linarith
  obtain ⟨U0,hU0,hU01,hsmall⟩ := bootstrap_coefficient_threshold
    ((2*B)^2*(1+K+3*K^2)) 0 ((a+1)/2) (by linarith)
  refine ⟨U0,hU0,hU01,C,hC,?_⟩
  intro T Umax W L hT hTU hUU hW hW1 hwidth Omega2 r phi hsol hgeom hDT hN
  have hUmax : Umax ≤ 1 := hUU.trans hU01
  have hUs : (2*B)^2*(1+K+3*K^2)*Umax^((a+1)/2) ≤ (1/2 : ℝ) :=
    (hsmall Umax (hT.trans hTU) hUU).1
  have hrows := first_scalar_source_rows hT hTU hW hB hsol hgeom hDT hN
  dsimp only at hrows
  obtain ⟨hX,hY,hXrow,hYrow⟩ := hrows
  have hb := first_scalar_coupled_bound hT hTU.le hUmax hW.le hW1 ha hn hA
    (show 0 ≤ 2*B by positivity) hK hwidth hX hY hXrow hYrow hUs
  intro p hp
  have hpU : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hT)).ne
  have hpneg : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hT)
  have hpI : |p.1| ∈ Icc T Umax := by
    rw [abs_of_neg hpneg]
    exact ⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩
  have hpt : |p.2| ∈ Icc 0 W := by
    rw [abs_of_nonpos hp.2.2]
    exact ⟨neg_nonneg.mpr hp.2.2,by linarith [hp.2.1]⟩
  have hpflip : (-|p.1|,-|p.2|) = p := by
    rw [abs_of_neg hpneg,abs_of_nonpos hp.2.2]
    simp
  have hh := hb |p.1| hpI |p.2| hpt
  dsimp only at hh
  rw [hpflip] at hh
  have hv := first_scalar_unweight hpU (hgeom p hp).1 hh.1
  have hu := first_scalar_unweight hpU (hgeom p hp).1 hh.2
  have he1 : |p.1|^(-(1/2) : ℝ)*|p.1|^(a+3/2) = |p.1|^(a+1) := by
    rw [← Real.rpow_add hpU]; congr 1; ring
  have he2 : |p.1|^(-(1/2) : ℝ)*|p.1|^(-(1/2) : ℝ) = |p.1|^(-(1 : ℝ)) := by
    rw [← Real.rpow_add hpU]; norm_num
  have hv' : |partialV (strip (-Umax) (-T) (-W)) phi p| ≤
      4*F*(|p.1|^(a+1)+|p.2|^(n-1)*|p.1|^(-(1/2) : ℝ)) := by
    apply hv.trans_eq
    dsimp [F]
    calc
      _ = 4*(A*(1+2*B*(1+2*K)))*
          (|p.1|^(-(1/2) : ℝ)*|p.1|^(a+3/2)+|p.2|^(n-1)*|p.1|^(-(1/2) : ℝ)) := by ring
      _ = _ := by rw [he1]
  have hu' : |partialU (strip (-Umax) (-T) (-W)) phi p| ≤
      2*G*|p.1|^(-(1 : ℝ)) := by
    apply hu.trans_eq
    dsimp [G]
    calc
      _ = 2*(A+4*B*A*(1+2*B*(1+2*K))*(1+K))*
          (|p.1|^(-(1/2) : ℝ)*|p.1|^(-(1/2) : ℝ)) := by ring
      _ = _ := by rw [he2]
  exact ⟨hv'.trans (mul_le_mul_of_nonneg_right hCF
    (add_nonneg (Real.rpow_nonneg hpU.le _)
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hpU.le _)))),
    hu'.trans (mul_le_mul_of_nonneg_right hCG (Real.rpow_nonneg hpU.le _))⟩

end CriticalCollapse.RiiEps
