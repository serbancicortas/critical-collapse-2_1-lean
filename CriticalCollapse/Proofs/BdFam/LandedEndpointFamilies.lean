module

public import CriticalCollapse.Proofs.BdFam.HigherClosedBounds
public import CriticalCollapse.Proofs.BdFam.Endpoint
public import CriticalCollapse.Proofs.BdFam.SourceB

@[expose] public section
namespace CriticalCollapse.BdFam.Landed
open Set Gt36

/-- Graph node BD-AT0, background half (P65-BONDI-DIFFS section 2.3).
All four complete background suppliers are imported and instantiated.
One coefficient precedes both canonical signs, cones, source fields and
closed charts. Adata is standing before the source cutoff. -/
theorem backgroundEndpointFamilies_source (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (Adata : ℝ) (hAdata : 0 < Adata) :
    ∃ U > 0, ∃ Cb > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ S Ω r φ → HasCenterData S (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) Adata Ω r φ →
      let P := regionIIV n c Λ uIn
      ∀ (D : Set (ℝ × ℝ)) (O R F : ℝ × ℝ → ℝ) (I : Set ℝ),
      P ⊆ D → D ⊆ closure P → IsDoubleNullSolution 3 Λ D O R F →
      EqOn O (fun p => (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω (Eiib299.chartW n p)) P →
      EqOn R (fun p => r (Eiib299.chartW n p)) P →
      EqOn F (fun p => φ (Eiib299.chartW n p)) P →
      (∀ p ∈ D, p.1 ≠ 0) → (∀ u ∈ I, u < 0) → (∀ u ∈ I, (u, 0) ∈ D) →
      ∀ u ∈ I, ∀ q : KFamily, |q.value D O R F (u, 0)| ≤ Cb * |u| ^ (-q.weight) := by
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := backgroundC0_full_closed n hn Λ hΛ Adata hAdata
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := backgroundScalar_closed n hn Λ hΛ Adata hAdata
  obtain ⟨UR,hUR,CR,hCR,HR⟩ := backgroundSecondRadius_closed n hn Λ hΛ Adata hAdata
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := backgroundSecondScalar_closed n hn Λ hΛ Adata hAdata
  let M := max 1 (C0 + C1 + CR + C2)
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hm0 : C0 ≤ M := by have := le_max_right 1 (C0 + C1 + CR + C2); linarith
  have hm1 : C1 ≤ M := by have := le_max_right 1 (C0 + C1 + CR + C2); linarith
  have hmR : CR ≤ M := by have := le_max_right 1 (C0 + C1 + CR + C2); linarith
  have hm2 : C2 ≤ M := by have := le_max_right 1 (C0 + C1 + CR + C2); linarith
  let B := M ^ 2
  have hB : 1 ≤ B := one_le_pow₀ hM
  have hMB : M ≤ B := by dsimp [B]; nlinarith
  have hB0 : 0 < B := by linarith
  let Cb := 1 + B + B ^ 2 + (B ^ 3 + B ^ 5) + B ^ 6 +
    (B ^ 11 + B ^ 5 + 2 * B ^ 4 * (B ^ 3 + B ^ 5)) +
    |Λ| * B ^ 2 + |Λ| * (B + B ^ 7)
  refine ⟨min U0 (min U1 (min UR U2)),by positivity,Cb,by dsimp [Cb]; positivity,?_⟩
  intro c hc uIn huIn Ω r φ S hRaw hCenter hCurve P D O R F I hPD hDense hSol eO eR eF hu huI hDI
  have hi0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,min_le_left U0 (min U1 (min UR U2))],huIn.2⟩
  have hi1 : uIn ∈ Ico (-U1) 0 := ⟨by
    linarith [huIn.1,(min_le_right U0 (min U1 (min UR U2))).trans (min_le_left U1 (min UR U2))],huIn.2⟩
  have hiR : uIn ∈ Ico (-UR) 0 := ⟨by
    linarith [huIn.1,((min_le_right U0 (min U1 (min UR U2))).trans
      (min_le_right U1 (min UR U2))).trans (min_le_left UR U2)],huIn.2⟩
  have hi2 : uIn ∈ Ico (-U2) 0 := ⟨by
    linarith [huIn.1,((min_le_right U0 (min U1 (min UR U2))).trans
      (min_le_right U1 (min UR U2))).trans (min_le_right UR U2)],huIn.2⟩
  have hi : D ⊆ closure (interior D) := hDense.trans
    ((closure_minimal (RiiOwnerB.regionIIV_calculus hn hc hΛ).2 isClosed_closure).trans
      (closure_mono (interior_mono hPD)))
  have hSol2 : IsDoubleNullSolution 2 Λ D O R F :=
    ⟨by norm_num,hSol.2.1,hSol.2.2.1.of_le (by norm_num),
      hSol.2.2.2.1.of_le (by norm_num),hSol.2.2.2.2.1.of_le (by norm_num),
      hSol.2.2.2.2.2.1,hSol.2.2.2.2.2.2⟩
  have hc0 := (H0 c hc uIn hi0 Ω r φ hRaw hCenter hCurve D O R F hPD hDense hSol2 eO eR hu).1
  have hc1 := H1 c hc uIn hi1 Ω r φ hRaw hCenter hCurve D F hPD hDense
    hSol.2.1 (hSol.2.2.2.2.1.of_le (by norm_num)) eF hu
  have hcR := HR c hc uIn hiR Ω r φ hRaw hCenter hCurve D R hPD hDense
    hSol.2.1 (hSol.2.2.2.1.of_le (by norm_num)) eR hu
  have hc2 := H2 c hc uIn hi2 Ω r φ hRaw hCenter hCurve D R F hPD hDense
    hSol.2.1 hSol.2.2.2.2.1 hSol.2.2.2.1.continuousOn eR eF hu
  have hv : ∀ p ∈ D, 0 < partialV D R p := by
    intro p hp
    have hX : 0 < |p.1| := abs_pos.mpr (hu p hp)
    exact (by positivity : 0 < C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) +
      |p.2| ^ (2 * (n : ℝ) - 1))).trans_le (hc0 p hp).2.2.2.2.1
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : n - 1 ≠ 0 := by omega
  have hn2 : n - 2 ≠ 0 := by omega
  have hne : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hne2 : 2 * (n : ℝ) - 2 ≠ 0 := by linarith
  have hne1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hinv : B⁻¹ ≤ C0⁻¹ := (inv_le_inv₀ hB0 hC0).2 (hm0.trans hMB)
  have hmInv : M⁻¹ ≤ C0⁻¹ := (inv_le_inv₀ hM0 hC0).2 hm0
  obtain ⟨Cb',hCb',_,HB⟩ := bdAt0_background_of_inputs hSol hi
    (fun p hp => (hv p hp).ne') hB huI hDI (a := c ^ 2)
    (by
      intro u hu'
      have h := hc0 (u,0) (hDI u hu')
      simp only [abs_zero,Real.zero_rpow hne,zero_mul,add_zero] at h
      have hUabs : 0 < |u| := abs_pos.mpr (huI u hu').ne
      have hr : 0 < R (u,0) := (by positivity : 0 < C0⁻¹ * |u|).trans_le h.1
      have hg : 0 < bondiGamma D O R (u,0) :=
        div_pos (hSol.2.2.2.2.2.1 _ (hDI u hu')) (hv _ (hDI u hu'))
      refine ⟨?_,?_,(mul_le_mul_of_nonneg_right hinv (by positivity)).trans h.2.2.2.2.1⟩
      · rw [abs_of_pos hr]
        exact h.2.1.trans (mul_le_mul_of_nonneg_right (hm0.trans hMB) (abs_nonneg _))
      · rw [abs_of_pos hg]
        have hg' := h.2.2.2.1
        rw [← Real.rpow_neg (abs_nonneg u)] at hg'
        exact hg'.trans (mul_le_mul_of_nonneg_right (hm0.trans hMB) (by positivity)))
    (by
      intro u hu'
      have h := hc1 (u,0) (hDI u hu')
      simp only [abs_zero,zero_pow hn1,zero_mul,zero_add] at h
      have hm := DoubleNull.partialU_partialV_comm
        (hSol.2.2.2.2.1.of_le (by norm_num) : ContDiffOn ℝ 2 F D)
        hSol.2.1 (hDI u hu') (hi (hDI u hu'))
      rw [hm] at h
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (hm1.trans hMB) (by positivity)),
        h.2.trans (mul_le_mul_of_nonneg_right (hm1.trans hMB) (by positivity))⟩)
    (by
      intro u hu'
      have h := (hcR (u,0) (hDI u hu')).1
      simp only [abs_zero,Real.zero_rpow hne1,Real.zero_rpow hne2,zero_mul,mul_zero,add_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hmR.trans hMB) (by positivity)))
    (by
      intro u hu'
      have h := (hc2 (u,0) (hDI u hu')).1
      simp only [abs_zero,zero_pow hn2,zero_add] at h
      have hlow : M⁻¹ * |u| ≤ R (u,0) :=
        (mul_le_mul_of_nonneg_right hmInv (abs_nonneg _)).trans (hc0 _ (hDI u hu')).1
      apply remove_sqrt_radius_weight (abs_pos.mpr (huI u hu').ne) hM hlow
      (convert h.trans (mul_le_mul_of_nonneg_right hm2 (by positivity)) using 1; ring_nf))
  rw [hCb'] at HB
  exact HB

/-- Graph nodes BD-AT0 and BD-B (P65-BONDI-DIFFS sections 2.3-2.4).
Instantiate all background predecessors internally. The only named analytic
input is the full S2-AT0-E conclusion, including order-zero gamma-bar.
The index may contain epsilon and the initial cone; one C8 works for all
indices and all eight families. Both source conclusions are stated directly. -/
theorem bdAt0_bdB_from_landed_background (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (Adata : ℝ) (hAdata : 0 < Adata) :
    ∃ U > 0, ∀ {J : Type*}
      {D De : J → Set (ℝ × ℝ)} {I : J → Set ℝ}
      {O R F Oe Re Fe Os rs ps : J → ℝ × ℝ → ℝ}
      {c uIn eps : J → ℝ} {eta : ℝ},
      (∀ j, (c j) ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) →
      (∀ j, uIn j ∈ Ico (-U) 0) →
      (∀ j, IsDoubleNullSolution 2 Λ
        {p : ℝ × ℝ | uIn j ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0} (Os j) (rs j) (ps j)) →
      (∀ j, HasCenterData {p : ℝ × ℝ | uIn j ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        (phiCenterLog (c j)) (Os j) (rs j) (ps j)) →
      (∀ j, HasCurveCData (c j) Λ (uIn j) (regionI (c j) Λ (uIn j)) Adata
        (Os j) (rs j) (ps j)) →
      (∀ j, regionIIV n (c j) Λ (uIn j) ⊆ D j ∧
        D j ⊆ closure (regionIIV n (c j) Λ (uIn j))) →
      (∀ j, EqOn (O j) (fun p => (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) *
        Os j (Eiib299.chartW n p)) (regionIIV n (c j) Λ (uIn j))) →
      (∀ j, EqOn (R j) (fun p => rs j (Eiib299.chartW n p)) (regionIIV n (c j) Λ (uIn j))) →
      (∀ j, EqOn (F j) (fun p => ps j (Eiib299.chartW n p)) (regionIIV n (c j) Λ (uIn j))) →
      (∀ j, IsDoubleNullSolution 3 Λ (D j) (O j) (R j) (F j)) →
      (∀ j p, p ∈ D j → p.1 ≠ 0) →
      (∀ j u, u ∈ I j → u < 0) → (∀ j u, u ∈ I j → (u, 0) ∈ D j) →
      (∀ j, 0 ≤ eps j ∧ eps j ≤ 1) →
      ∀ (_hS2At0E : ∃ Ce : ℝ, 0 < Ce ∧ ∀ j u, u ∈ I j →
        (∀ q : KFamily, |q.value (De j) (Oe j) (Re j) (Fe j) (u, 0)| ≤ Ce * |u| ^ (-q.weight)) ∧
        |bondiGammabar (De j) (Re j) (u, 0)| ≤ Ce),
      ∃ C8 : ℝ, 0 < C8 ∧
        (∀ j u, u ∈ I j → ∀ q : KFamily,
          |q.value (De j) (Oe j) (Re j) (Fe j) (u, 0)| +
          |q.value (D j) (O j) (R j) (F j) (u, 0)| ≤ C8 * |u| ^ (-q.weight)) ∧
        (∀ j u, u ∈ I j → |u| ^ eta ≤ eps j / C8 → ∀ q : KFamily,
          |q.value (De j) (Oe j) (Re j) (Fe j) (u, 0) -
            q.scale (eps j) * q.value (D j) (O j) (R j) (F j) (u, 0)| ≤
          eps j * |u| ^ (-q.weight - eta)) := by
  obtain ⟨U,hU,Cb,hCb,HB⟩ := backgroundEndpointFamilies_source n hn Λ hΛ Adata hAdata
  refine ⟨U,hU,?_⟩
  intro J D De I O R F Oe Re Fe Os rs ps c uIn eps eta
    hc hcone hRaw hCenter hCurve hDomain eO eR eF hSol hu huI hDI heps hS2At0E
  obtain ⟨Ce,hCe,HE⟩ := hS2At0E
  have hBack (j : J) := HB (c j) (hc j) (uIn j) (hcone j) (Os j) (rs j) (ps j)
    (hRaw j) (hCenter j) (hCurve j) (D j) (O j) (R j) (F j) (I j)
    (hDomain j).1 (hDomain j).2 (hSol j) (eO j) (eR j) (eF j) (hu j) (huI j) (hDI j)
  have hAt0 (j : J) (u : ℝ) (hI : u ∈ I j) (q : KFamily) :
      |q.value (De j) (Oe j) (Re j) (Fe j) (u,0)| +
      |q.value (D j) (O j) (R j) (F j) (u,0)| ≤ (Ce + Cb) * |u| ^ (-q.weight) := by
    calc
      _ ≤ Ce * |u| ^ (-q.weight) + Cb * |u| ^ (-q.weight) :=
        add_le_add ((HE j u hI).1 q) (hBack j u hI q)
      _ = _ := by ring
  refine ⟨Ce + Cb,add_pos hCe hCb,hAt0,?_⟩
  intro j u hI hsmall
  exact BdFam.bdB_of_inputs (huI j u hI) (heps j).1 (heps j).2
    (add_pos hCe hCb) (hAt0 j u hI) hsmall

end CriticalCollapse.BdFam.Landed
