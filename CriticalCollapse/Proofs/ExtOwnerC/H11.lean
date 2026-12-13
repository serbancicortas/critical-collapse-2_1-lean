module

public import CriticalCollapse.Proofs.P51x289.Lapse
public import CriticalCollapse.Proofs.P51x289.Family

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open P51x289
open Set

/-- Graph node P51E3-H11 (P51-E3-ROWS L232–253): the source formula
K11 = CB [CH^2 + VE (CB^2 + |Lambda| CB/2)] follows from BASE and
order-zero agreement with the background. The full BASE and convergence conclusions
are explicit; the unused MIX binder from the prior export is removed. Tangential matching and the bound for d_u log lapse
on V=0 are proved from source data; no such bound is added as a premise. -/
theorem p51e3H11_of_inputs (n k : ℕ) (Λ κ C_H C_B V_E χ : ℝ)
    (hCH : 1 ≤ C_H) (hCB : 1 ≤ C_B)
    {uIn V₀ : ℝ} (huIn : uIn < 0) (huIn1 : |uIn| ≤ 1)
    (hV₀ : 0 < V₀) (hVE : V₀ ≤ V_E)
    (B : ExteriorBackground k n Λ κ C_H uIn) (F : ExteriorAuxiliaryFamily B V₀)
    (ΩE rE φE : ℝ × ℝ → ℝ) :
    let D := exterior uIn V₀
    let w := Elem.b0c n^2+1
    (hP51E3Base : ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φE p| ∧ |partialU D φE p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φE) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |rE p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D rE p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D rE p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] rE) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ ΩE p ∧ ΩE p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (ΩE q))) p| ≤ C_B*|p.1|^((j:ℝ)*w))) →
    (hConvergenceAndLimitSolution : (IsDoubleNullSolution k Λ (exterior uIn V₀) ΩE rE φE ∧
      localCkLimit k uIn V₀ F.lapse ΩE ∧ localCkLimit (k+1) uIn V₀ F.radius rE ∧
      localCkLimit k uIn V₀ F.scalar φE ∧
      localCkLimit k uIn V₀ (fun ε p => Real.log (F.lapse ε p)) (fun p => Real.log (ΩE p)) ∧ (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -uIn → ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let K := exteriorAux uIn ε₀ V₀
      ∀ j : ℕ, ∀ p ∈ K,
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.lapse ε) K p-iteratedFDerivWithin ℝ j ΩE K p‖ ≤ C₀*ε^χ) ∧
        (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (F.radius ε) K p-iteratedFDerivWithin ℝ j rE K p‖ ≤ C₀*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.scalar ε) K p-iteratedFDerivWithin ℝ j φE K p‖ ≤ C₀*ε^χ)) ∧ (∀ u ∈ Ico uIn 0, ΩE (u,0) = B.lapse (u,0) ∧ rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0)))) →
    ∀ p ∈ D, |partialU D ΩE p| ≤
      C_B*(C_H^2+V_E*(C_B^2+|Λ| *C_B/2))*|p.1|^(w-2) := by
  dsimp only
  intro hBase hConv
  obtain ⟨hs,_hΩ,_hr,_hφ,_hl,_hrate,hagree⟩ := hConv
  let I := Ico uIn 0
  let D := exterior uIn V₀
  let w := Elem.b0c n^2+1
  have hIn : I.Nontrivial := by
    refine ⟨uIn,⟨le_rfl,huIn⟩,uIn/2,⟨by linarith,by linarith⟩,?_⟩
    linarith
  have hIU := Calc.uniqueDiffOn_of_ordConnected ordConnected_Ico hIn
  have hCHp : 0 < C_H := by linarith
  have hk : k ≠ 0 := by have := hs.1; omega
  intro p hp
  have hpu : p.1 < 0 := hp.1.2
  have hx : 0 < |p.1| := abs_pos.mpr hpu.ne
  have hx1 : |p.1| ≤ 1 := by
    have hle : |p.1| ≤ |uIn| := by
      rw [abs_of_neg hpu,abs_of_neg huIn]
      linarith [hp.1.1]
    exact hle.trans huIn1
  apply lapse_u_bound ordConnected_Ico hIn hV₀ hVE hp.1 hp.2 hx hx1
    (show 0 ≤ Elem.b0c n^2+1 by positivity) (by linarith) (sq_nonneg C_H) hs
  · intro t ht
    obtain ⟨_h1,h2,_⟩ := hBase (p.1,t) ⟨hp.1,ht⟩
    simpa only [exterior,Real.rpow_neg_one] using h2.2
  · intro t ht
    obtain ⟨_h1,_h2,h3,_⟩ := hBase (p.1,t) ⟨hp.1,ht⟩
    simpa only [exterior,Function.iterate_one,Nat.cast_one,one_mul] using h3 1 le_rfl (by have := hs.1; omega)
  · intro t ht
    obtain ⟨_h1,_h2,_h3,_h5,_h6,_h7,_h8,h10,_⟩ := hBase (p.1,t) ⟨hp.1,ht⟩
    exact h10.2
  · have hp0 : (p.1,0) ∈ D := ⟨hp.1,le_rfl,hV₀.le⟩
    have htraceU : partialU (exterior uIn V₀) ΩE (p.1,0) = partialU B.domain B.lapse (p.1,0) := by
      apply partialU_trace_eq (I := Ico uIn 0) (D := exterior uIn V₀)
        (E := B.domain) (f := ΩE) (g := B.lapse) hIU hp.1
        (fun s hs => ⟨hs,le_rfl,hV₀.le⟩) B.cone
        (hs.2.2.1.differentiableOn (by exact_mod_cast hk) _ hp0)
        (B.solution.2.2.1.differentiableOn (by exact_mod_cast hk) _ (B.cone _ hp.1))
      intro s hs
      exact (hagree s hs).1
    have hlog := GT03.partialU_log (hs.2.1 _ hp0)
      (hs.2.2.1.differentiableOn (by exact_mod_cast hk) _ hp0)
      (hs.2.2.2.2.2.1 _ hp0).ne'
    change |partialU (exterior uIn V₀) (fun q => Real.log (ΩE q)) (p.1,0)| ≤ C_H^2*|p.1|^(-1:ℝ)
    rw [hlog]
    apply log_slope_bound (w := Elem.b0c n^2+1) (hs.2.2.2.2.2.1 _ hp0) hCHp hx
    · rw [(hagree p.1 hp.1).1]
      simpa only [add_sub_cancel_right] using (B.h10 p.1 hp.1).1
    · rw [htraceU]
      simpa only [show (Elem.b0c n^2+1)-2 = Elem.b0c n^2-1 by ring] using B.h11 p.1 hp.1

end CriticalCollapse.ExtOwnerC
