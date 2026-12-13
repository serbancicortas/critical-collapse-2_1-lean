module

public import CriticalCollapse.Proofs.RiiEps.SecondOrderSourceChain
public import CriticalCollapse.Proofs.RiiEps.SecondLapseStep
public import CriticalCollapse.Proofs.RiiEps.ThirdRadiusStep

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set

/-- Graph node STRIP2-G, quantitative rows through G4 for the radius
(STRIP2-CLOSE §§4.2–4.5): a common coefficient controls both first scalar
rows, both lapse rows, G2, G3, and the third radius derivative. The
standing input constants precede the common cone threshold. -/
theorem second_order_source_chain_with_lapse_and_radius (a n A B K L : ℝ)
    (ha : 1/2 ≤ a) (hn : 4 ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K) :
    ∃ U0 > 0, U0 ≤ 1 ∧ ∃ C > 0,
      ∀ T Umax W : ℝ, 0 < T → T < Umax → Umax ≤ U0 → 0 < W → W ≤ 1 →
      W^n ≤ K*T^((a+2)/2) →
      ∀ Omega2 r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 L (strip (-Umax) (-T) (-W)) Omega2 r phi →
      (∀ p ∈ strip (-Umax) (-T) (-W),
        |p.1|/4 ≤ r p ∧ |r p| ≤ B*|p.1| ∧
        |partialV (strip (-Umax) (-T) (-W)) r p| ≤ B*(|p.1|^(a+2)+|p.2|^(2*n-1)) ∧
        |partialU (strip (-Umax) (-T) (-W)) r p| ≤ B ∧ Omega2 p ≤ B*|p.1|^a) →
      (∀ t ∈ Icc 0 W,
        |Real.sqrt (r (-T,-t))*partialV (strip (-Umax) (-T) (-W)) phi (-T,-t)| ≤
          A*(T^(a+3/2)+t^(n-1))) →
      (∀ U ∈ Icc T Umax,
        |Real.sqrt (r (-U,-W))*partialU (strip (-Umax) (-T) (-W)) phi (-U,-W)| ≤
          A*U^(-(1/2) : ℝ)) →
      (∀ t ∈ Icc 0 W,
        |partialV (strip (-Umax) (-T) (-W)) (fun p => Real.log (Omega2 p)) (-T,-t)| ≤
          A*(T^(a+1)+t^(n-1-n/(a+2)))) →
      (∀ t ∈ Icc 0 W,
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) phi) (-T,-t)| ≤
          A*(T^(2*a+2)+t^(n-2)*T^(-(1/2) : ℝ))) →
      (∀ t ∈ Icc 0 W,
        let D := strip (-Umax) (-T) (-W)
        |partialV D (partialV D (fun q => Real.log (Omega2 q))) (-T,-t)| ≤
          A*(T^(2*a+2)+t^(n-2-n/(a+2)))) →
      ∀ p ∈ strip (-Umax) (-T) (-W),
        |partialV (strip (-Umax) (-T) (-W)) phi p| ≤
          C*(|p.1|^(a+1)+|p.2|^(n-1)*|p.1|^(-(1/2) : ℝ)) ∧
        |partialU (strip (-Umax) (-T) (-W)) phi p| ≤ C*|p.1|^(-(1 : ℝ)) ∧
        |partialV (strip (-Umax) (-T) (-W)) (fun q => Real.log (Omega2 q)) p| ≤
          C*(|p.1|^(a+1)+|p.2|^(n-1-n/(a+2))) ∧
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) r) p| ≤
          C*(|p.1|^(2*a+3)+|p.1|^(a+2)*|p.2|^(n-1-n/(a+2))+|p.2|^(2*n-2)) ∧
        |partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) phi) p| ≤
          C*(|p.1|^(2*a+2)+|p.2|^(n-2)*|p.1|^(-(1/2) : ℝ)) ∧
        |partialV (strip (-Umax) (-T) (-W))
          (partialV (strip (-Umax) (-T) (-W)) (fun q => Real.log (Omega2 q))) p| ≤
          C*(|p.1|^(2*a+2)+|p.2|^(n-2-n/(a+2))) ∧
        |partialV (strip (-Umax) (-T) (-W))
          (partialV (strip (-Umax) (-T) (-W)) (partialV (strip (-Umax) (-T) (-W)) r)) p| ≤
          C*(|p.1|^(3*a+4)+|p.1|^(a+2)*|p.2|^(n-2-n/(a+2))+|p.2|^(2*n-3)) := by
  obtain ⟨U0,hU0,hU01,S,hS,hsecond⟩ :=
    second_order_source_chain a n A B K L (by linarith only [ha]) (by linarith only [hn]) hA hB hK
  let M := 1+A+B+S
  let L2 := M+(2*M^3+M^2+(|L|/2)*M^2)*(5+2*K*(5+K+K^2))
  let M2 := M+L2
  let R3 := M2^3*(8+2*K+2*K^2)
  let C := M2+R3
  have hM1 : 1 ≤ M := by dsimp only [M]; linarith only [hA,hB,hS]
  have hM : 0 ≤ M := zero_le_one.trans hM1
  have hAM : A ≤ M := by dsimp only [M]; linarith only [hA,hB,hS]
  have hBM : B ≤ M := by dsimp only [M]; linarith only [hA,hB,hS]
  have hSM : S ≤ M := by dsimp only [M]; linarith only [hA,hB,hS]
  have hL2 : 0 ≤ L2 := by dsimp only [L2]; positivity
  have hMM2 : M ≤ M2 := le_add_of_nonneg_right hL2
  have hLM2 : L2 ≤ M2 := le_add_of_nonneg_left hM
  have hM21 : 1 ≤ M2 := hM1.trans hMM2
  have hM2 : 0 ≤ M2 := zero_le_one.trans hM21
  have hR3 : 0 ≤ R3 := by dsimp only [R3]; positivity
  have hMC : M2 ≤ C := le_add_of_nonneg_right hR3
  have hRC : R3 ≤ C := le_add_of_nonneg_left hM2
  have hC : 0 < C := zero_lt_one.trans_le (hM21.trans hMC)
  have scale {x z c d : ℝ} (hx : |x| ≤ c*z) (hz : 0 ≤ z) (hcd : c ≤ d) : |x| ≤ d*z :=
    hx.trans (mul_le_mul_of_nonneg_right hcd hz)
  refine ⟨U0,hU0,hU01,C,hC,?_⟩
  intro T Umax W hT hTU hUU hW hW1 hwidth Omega2 r phi hsol hgeom hDT hN hDTL hDTP hDTL2
  let D := strip (-Umax) (-T) (-W)
  have hrows := hsecond T Umax W hT hTU hUU hW hW1 hwidth Omega2 r phi hsol hgeom hDT hN hDTL hDTP
  have hLapse : ∀ p ∈ D,
      |partialV D (partialV D (fun q => Real.log (Omega2 q))) p| ≤
        L2*(|p.1|^(2*a+2)+|p.2|^(n-2-n/(a+2))) := by
    apply second_lapse_from_solution hT hTU (hUU.trans hU01) hW hW1 ha hn hK hM hwidth hsol
    · intro p hp
      obtain ⟨hr,_,hrv,hru,hO⟩ := hgeom p hp
      obtain ⟨hpv,hpu,hl,_,hpvv⟩ := hrows p hp
      exact ⟨hr,hru.trans hBM,scale hrv (by positivity) hBM,scale hpu (by positivity) hSM,
        scale hpv (by positivity) hSM,scale hpvv (by positivity) hSM,
        hO.trans (mul_le_mul_of_nonneg_right hBM (by positivity)),scale hl (by positivity) hSM⟩
    · intro t ht
      exact scale (hDTL2 t ht)
        (add_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg ht.1 _)) hAM
  intro p hp
  let U := |p.1|
  let t := |p.2|
  have huNeg : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hT)
  have hU : 0 < U := abs_pos.mpr huNeg.ne
  have hUI : U ∈ Icc T Umax := by
    dsimp [U]; rw [abs_of_neg huNeg]
    exact ⟨by linarith only [hp.1.2],by linarith only [hp.1.1]⟩
  have ht : t ∈ Icc 0 W := by
    dsimp [t]; rw [abs_of_nonpos hp.2.2]
    exact ⟨neg_nonneg.mpr hp.2.2,by linarith only [hp.2.1]⟩
  have hw' : t^n ≤ K*U^((a+2)/2) :=
    ((Real.rpow_le_rpow ht.1 ht.2 (by linarith only [hn])).trans hwidth).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hUI.1 (by linarith only [ha])) (zero_le_one.trans hK))
  obtain ⟨_,hr,hrv,_,_⟩ := hgeom p hp
  obtain ⟨hpv,hpu,hl,hrvv,hpvv⟩ := hrows p hp
  have hRadius : |partialV D (partialV D (partialV D r)) p| ≤
      R3*(U^(3*a+4)+U^(a+2)*t^(n-2-n/(a+2))+t^(2*n-3)) :=
    third_radius_from_solution hsol hp hU (hUI.2.trans (hUU.trans hU01))
      ht.1 (ht.2.trans hW1) ha hn hK hM21 hw'
      (scale hr hU.le (hBM.trans hMM2)) (scale hrv (by positivity) (hBM.trans hMM2))
      (scale hrvv (by positivity) (hSM.trans hMM2))
      (scale hpv (by positivity) (hSM.trans hMM2)) (scale hpvv (by positivity) (hSM.trans hMM2))
      (scale hl (by positivity) (hSM.trans hMM2)) (scale (hLapse p hp) (by positivity) hLM2)
  have hSC : S ≤ C := hSM.trans (hMM2.trans hMC)
  exact ⟨scale hpv (by positivity) hSC,scale hpu (by positivity) hSC,
    scale hl (by positivity) hSC,scale hrvv (by positivity) hSC,scale hpvv (by positivity) hSC,
    scale (hLapse p hp) (by positivity) (hLM2.trans hMC),scale hRadius (by positivity) hRC⟩

end CriticalCollapse.RiiEps
