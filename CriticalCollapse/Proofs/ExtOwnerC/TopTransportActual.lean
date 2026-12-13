module

public import CriticalCollapse.Proofs.Cm232.Residual
public import CriticalCollapse.Proofs.P51x289.TopTransport

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-dvk,
classical top-jet step (main-2026-12-04.tex L2278–2284): the actual
normal difference jet has its classical u-slice derivative through order
k, supplied by the two PDEs. No order k+1 scalar regularity is used. -/
theorem difference_top_hasDeriv {k : ℕ} {a b T Λ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ} (hab : a < b) (hT : 0 < T)
    (hδ : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hε : IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) Ωε rε φε)
    (hrδ : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rδ p)
    (hrε : ∀ p ∈ Icc a b ×ˢ Icc 0 T, 0 < rε p)
    {p : ℝ × ℝ} (hp : p ∈ Icc a b ×ˢ Icc 0 T) :
    let D := Icc a b ×ˢ Icc 0 T
    let Φ := fun p => φδ p-φε p
    HasDerivWithinAt (fun u => ((partialV D)^[k] Φ) (u,p.2))
      (Cm232.mixedV (Icc a b) D k Φ p) (Icc a b) p.1 := by
  dsimp only
  have hIn : (Icc a b).Nontrivial := ⟨a,⟨le_rfl,hab.le⟩,b,⟨hab.le,le_rfl⟩,hab.ne⟩
  have hJn : (Icc 0 T).Nontrivial := ⟨0,⟨le_rfl,hT.le⟩,T,⟨hT.le,le_rfl⟩,hT.ne⟩
  have hdδ := Cm232.scalar_jet_differentiable_u ordConnected_Icc ordConnected_Icc hIn hJn hδ hrδ (n := k) le_rfl hp
  have hdε := Cm232.scalar_jet_differentiable_u ordConnected_Icc ordConnected_Icc hIn hJn hε hrε (n := k) le_rfl hp
  have he (u : ℝ) (hu : u ∈ Icc a b) :=
    Cm232.normal_sub hδ.2.1 k hδ.2.2.2.2.1 hε.2.2.2.2.1 (x := (u,p.2)) ⟨hu,hp.2⟩
  exact ((hdδ.sub hdε).congr he (he p.1 hp.1)).hasDerivWithinAt

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-dvk,
actual-field integrating-factor step (main-2026-12-04.tex L2281–2284):
the source residual bound integrates to the outgoing-edge-plus-bulk
estimate for the actual top difference jet. The top slice derivative is
proved from the two PDEs, and the integrating factor is sqrt(radius). -/
theorem difference_top_edge_bulk {k : ℕ} {a ε T Λ χ q C : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hε : 0 < ε) (ha : a < -ε) (hT : 0 < T) (hC : 0 ≤ C) (hq : 1 ≤ q)
    (hδ : IsDoubleNullSolution k Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωδ rδ φδ)
    (hεsol : IsDoubleNullSolution k Λ (Icc a (-ε) ×ˢ Icc 0 T) Ωε rε φε)
    (hrε : ∀ p ∈ Icc a (-ε) ×ˢ Icc 0 T, 0 < rε p) :
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let Φ := fun p => φδ p-φε p
    (∀ p ∈ D, |p.1|/4 ≤ rδ p ∧ rδ p ≤ |p.1|) →
    (∀ p ∈ D, |2*Cm232.mixedV (Icc a (-ε)) D k Φ p+
      partialU D (fun s => Real.log (rδ s)) p*((partialV D)^[k] Φ) p| ≤
        C*ε^χ*p.2*|p.1|^(q-1)) →
    ∀ p ∈ D, |((partialV D)^[k] Φ) p| ≤
      2*|((partialV D)^[k] Φ) (-ε,p.2)|+C*ε^χ*p.2*|p.1|^q := by
  dsimp only
  intro hrad hres p hp
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let Φ := fun p => φδ p-φε p
  have hpos : ∀ p ∈ D, 0 < rδ p := by
    intro p hp
    have hpu : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hε)
    exact (div_pos (abs_pos.mpr hpu.ne) (by norm_num)).trans_le (hrad p hp).1
  have hsub : Icc p.1 (-ε) ⊆ Icc a (-ε) := Icc_subset_Icc hp.1.1 le_rfl
  have hh := P51x289.radius_transport_bound hp.1.2 (neg_neg_of_pos hε)
    (A := C*ε^χ*p.2) (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hε.le _)) hp.2.1) hq
    (r := fun u => rδ (u,p.2)) (dr := fun u => partialU D rδ (u,p.2))
    (g := fun u => ((partialV D)^[k] Φ) (u,p.2))
    (dg := fun u => Cm232.mixedV (Icc a (-ε)) D k Φ (u,p.2))
    (f := fun u => 2*Cm232.mixedV (Icc a (-ε)) D k Φ (u,p.2)+
      partialU D (fun s => Real.log (rδ s)) (u,p.2)*((partialV D)^[k] Φ) (u,p.2))
    (by
      intro u hu
      exact (Calc.hasDerivWithinAt_slice_partialU (p := (u,p.2)) hp.2
        (hδ.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))
          (u,p.2) ⟨hsub hu,hp.2⟩)).mono hsub)
    (fun u hu => (difference_top_hasDeriv ha hT hδ hεsol hpos hrε (p := (u,p.2)) ⟨hsub hu,hp.2⟩).mono hsub)
    (fun u hu => (hrad (u,p.2) ⟨hsub hu,hp.2⟩).1)
    (fun u hu => (hrad (u,p.2) ⟨hsub hu,hp.2⟩).2)
    (fun u hu => hres (u,p.2) ⟨hsub hu,hp.2⟩)
    (by
      intro u hu
      have hlog := (Cm232.log_coefficients (p := (u,p.2)) hδ.2.1
        (hδ.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hpos ⟨hsub hu,hp.2⟩).1
      rw [hlog])
  exact hh

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-dvk,
outgoing-edge absorption (main-2026-12-04.tex L2284): both the strong PSI exponent and the weak PSI-prime exponent
are absorbed whenever s >= chi+q. The resulting coefficient is explicit. -/
theorem difference_top_edge_absorb {ε x V χ q s C_edge C_res g edge : ℝ}
    (hε : 0 < ε) (hεx : ε ≤ x) (hx1 : x ≤ 1) (hV : 0 ≤ V)
    (hq : 0 ≤ q) (hs : χ+q ≤ s) (hC : 0 ≤ C_edge)
    (hedge : |edge| ≤ C_edge*V*ε^s)
    (hbulk : |g| ≤ 2*|edge|+C_res*ε^χ*V*x^q) :
    |g| ≤ (2*C_edge+C_res)*ε^χ*V*x^q := by
  have hε1 : ε ≤ 1 := hεx.trans hx1
  have hpow : ε^s ≤ ε^χ*x^q := by
    calc
      ε^s ≤ ε^(χ+q) := Real.rpow_le_rpow_of_exponent_ge hε hε1 hs
      _ = ε^χ*ε^q := Real.rpow_add hε χ q
      _ ≤ ε^χ*x^q := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hε.le hεx hq) (Real.rpow_nonneg hε.le _)
  have he : |edge| ≤ C_edge*ε^χ*V*x^q := by
    calc
      _ ≤ C_edge*V*ε^s := hedge
      _ ≤ C_edge*V*(ε^χ*x^q) := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC hV)
      _ = _ := by ring
  nlinarith

end CriticalCollapse.ExtOwnerC
