module

public import CriticalCollapse.Proofs.BnChainC.Family
public import CriticalCollapse.Proofs.BnChainC.CentreGeometry
public import CriticalCollapse.Proofs.BnChainC.SecondTransport
public import CriticalCollapse.Proofs.BnChainB.RadialInterval

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set

/-- Graph node BN-14, actual area-radius member
: the full backward solution and
positive radial derivative construct the C4 inverse and the C3
member on the common closed radial interval. Inverse regularity is
a conclusion, including its endpoints. -/
theorem bn14_member_of_backward_solution {Λ u a b rIn μ : ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hrIn : 0 < rIn) (hμ : 0 < μ)
    (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hm : MapsTo (fun v : ℝ => (u,v)) (Icc a b) D)
    (hpos : ∀ v ∈ Icc a b, 0 < partialV D r (u,v))
    (hcentre : r (u,a)=0) (hmargin : rIn+μ ≤ r (u,b)) :
    let ξ := Function.invFunOn (fun v => r (u,v)) (Icc a b)
    ContDiffOn ℝ 4 ξ (Icc 0 (r (u,b))) ∧
      InvOn ξ (fun v => r (u,v)) (Icc a b) (Icc 0 (r (u,b))) ∧
      ContDiffOn ℝ 3 (fun ρ => φ (u,ξ ρ)) (Icc 0 rIn) := by
  have hline : ∀ n : ℕ, ContDiffOn ℝ n (fun v : ℝ => ((u,v) : ℝ × ℝ)) (Icc a b) :=
    fun _ => contDiffOn_const.prodMk contDiffOn_id
  have cr := hs.2.2.2.1.comp (hline 4) hm
  have cφ := hs.2.2.2.2.1.comp (hline 3) hm
  have hd (v : ℝ) (hv : v ∈ Icc a b) :
      derivWithin (fun x => r (u,x)) (Icc a b) v = partialV D r (u,v) :=
    (bnc08_vertical_derivative
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hm hv)) hm).derivWithin
        (uniqueDiffOn_Icc hab v hv)
  obtain ⟨_,_,_,ci,hi,cd⟩ := BnChainB.bn10_radial_inverse hab hrIn hμ cr cφ
    (fun v hv => by rw [hd v hv]; exact hpos v hv) hcentre hmargin
  exact ⟨ci,hi,cd⟩

/-- Graph node BN-14, actual nonpositive family assembly
: apply the derived radial inverse
to every backward solution, then include the supplied background
datum at zero. No scalar trace regularity or inverse regularity is
assumed separately from the actual source solution. -/
theorem bn14_family_of_backward_solutions {Λ u rIn εFam : ℝ}
    {a b μ : ℝ → ℝ} {D : ℝ → Set (ℝ × ℝ)}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {background : ℝ → ℝ}
    (hrIn : 0 < rIn)
    (hbackground : ContDiffOn ℝ 3 background (Icc 0 rIn))
    (hwidth : ∀ ε ∈ Ioo 0 εFam, a ε < b ε)
    (hμ : ∀ ε ∈ Ioo 0 εFam, 0 < μ ε)
    (hs : ∀ ε ∈ Ioo 0 εFam, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε))
    (hm : ∀ ε ∈ Ioo 0 εFam,
      MapsTo (fun v : ℝ => (u,v)) (Icc (a ε) (b ε)) (D ε))
    (hpos : ∀ ε ∈ Ioo 0 εFam, ∀ v ∈ Icc (a ε) (b ε), 0 < partialV (D ε) (r ε) (u,v))
    (hcentre : ∀ ε ∈ Ioo 0 εFam, r ε (u,a ε)=0)
    (hmargin : ∀ ε ∈ Ioo 0 εFam, rIn+μ ε ≤ r ε (u,b ε)) :
    ∀ lam ∈ Ioc (-εFam) 0,
      ContDiffOn ℝ 3
        (negativeFamily (fun ε v => φ ε (u,v))
          (fun ε => Function.invFunOn (fun v => r ε (u,v)) (Icc (a ε) (b ε)))
          background lam) (Icc 0 rIn) := by
  intro lam hlam
  by_cases hneg : lam < 0
  · have he : -lam ∈ Ioo 0 εFam := ⟨by linarith,by linarith [hlam.1]⟩
    rw [(bnDef_members _ _ background).2 lam hneg]
    exact (bn14_member_of_backward_solution (hwidth _ he) hrIn (hμ _ he)
      (hs _ he) (hm _ he) (hpos _ he) (hcentre _ he) (hmargin _ he)).2.2
  · have hz : lam=0 := by linarith [hlam.2]
    rw [hz,(bnDef_members _ _ background).1]
    exact hbackground

/-- Graph node BN-21, prescribed epsilon_3: the printed C0 difference estimate is absorbed by half
the background radial gap. The source cutoff is retained exactly,
with eta fixed before the cone and epsilon. -/
theorem bn21_source_cutoff {U c η κ Vflat Cc ε rE rBg rIn : ℝ}
    (hU : 0 < U) (hκ : 0 < κ) (hV : 0 < Vflat) (hC : 0 < Cc)
    (he : ε ≤ κ*Vflat*U^η/(8*Cc))
    (hdiff : |rE-rBg| ≤ Cc*ε*U^(c^2+2-η))
    (hgap : (κ/4)*Vflat*U^(c^2+2) ≤ rIn-rBg) :
    2*rE < 2*rIn := by
  have hpow : U^η*U^(c^2+2-η)=U^(c^2+2) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have he' : Cc*ε ≤ κ*Vflat*U^η/8 := by
    have H := (le_div_iff₀ (by positivity : 0 < 8*Cc)).mp he
    nlinarith
  have herr : |rE-rBg| ≤ κ*Vflat*U^(c^2+2)/8 := by
    calc
      _ ≤ Cc*ε*U^(c^2+2-η) := hdiff
      _ ≤ (κ*Vflat*U^η/8)*U^(c^2+2-η) :=
        mul_le_mul_of_nonneg_right he' (Real.rpow_pos_of_pos hU _).le
      _ = κ*Vflat*U^(c^2+2)/8 := by rw [div_mul_eq_mul_div,mul_assoc,hpow]
  have hpositive : 0 < κ*Vflat*U^(c^2+2) := by positivity
  have hle := (abs_le.mp herr).2
  linarith

end CriticalCollapse.BnChainC
