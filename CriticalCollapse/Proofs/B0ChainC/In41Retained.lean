module

public import CriticalCollapse.Proofs.B0ChainC.TableMono
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.PointwiseClosed
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.LapseThirdClosed
public import CriticalCollapse.Proofs.RiiOwnerA.ScalarLeadingCurveData

@[expose] public section
namespace CriticalCollapse.B0ChainC
open CriticalCollapse.B0ChainA CriticalCollapse.B0ChainARecovery
open Set Filter Topology B0 B0x287 Elem
open scoped ContDiff

/-- Graph node B0-IN41 (BRANCH-ZERO L.114-144): construct the actual
source on both charts, with complete IN31 data, C1 matching, all six pure-V
extensions, every quantitative row, relative A4, and the H1 ansatz/energy
clauses. One coefficient and cutoff precede the cone and all fields.
The source datum A is selected internally by the centre-data construction. -/
theorem b0In41_retained_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C_I > 0, ∀ uIn ∈ Ico (-U) 0,
    ∃ Ω r φ ΩV rV φV : ℝ × ℝ → ℝ,
    (      let D := toUV n '' B0.regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let _dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => ΩV p / dV rV p
      let logQ := fun p => Real.log (ΩV p)
(∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ rV p ∧ rV p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV rV p ∧
        dV rV p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ ΩV p ∧ ΩV p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φV leading asymptotic`
        |dU φV p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φV II`
        |dV φV p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φV) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 rV II`
        |dV (dV rV) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU rV) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φV II`
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φV)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of rV II`
        |dU (dU (dV rV)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 rV II`
        |dV (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φV II`
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 rV II`
        |dV (dV (dV (dV rV))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3)))) ∧
    ( let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω r φ) ∧
      ContDiffOn ℝ ∞ Ω RI ∧ ContDiffOn ℝ ∞ r RI ∧ ContDiffOn ℝ ∞ φ RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) Ω r φ ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI r p = -(1/2) ∧
        hawkingMass Λ RI Ω r p = 0)) ∧
    ( let RI := B0.regionI n Λ uIn;
      let R := B0.regionII n Λ uIn;
      let RV := toUV n '' R;
      let q := b0c n ^ 2;
      let N : ℝ := n;
      let l : ℝ × ℝ → ℝ := fun p => Real.log (ΩV p);
      let dU := partialU RV;
      let dV := partialV RV;
      let uC : ℝ → ℝ := fun V => uCurve (b0c n) Λ (-|V| ^ (2 * n));
      let X1 : Fin 3 → ℝ × ℝ → ℝ := ![φ,fun p => Real.log (Ω p),r];
      let X2 : Fin 3 → ℝ × ℝ → ℝ := ![φ,fun p => Real.log (Ω p),r];
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (r (uCurve (b0c n) Λ v,v)) *
          partialV RI φ (uCurve (b0c n) Λ v,v) /
          partialV RI r (uCurve (b0c n) Λ v,v);
      let φC : ℝ → ℝ := fun u => φ (u,b0vC n Λ u);
      let φa := phiA (b0c n) Λ θC φC;
      let ψ : ℝ × ℝ → ℝ := fun p => φV p - φa (p.1,-|p.2|^(2*n));
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R Ω r φ) ∧
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RV ΩV rV φV) ∧
      (∀ p ∈ R,
        ΩV (toUV n p) = 2*N* |b0Vchart n p.2|^(2*N-1)*Ω p ∧
        rV (toUV n p) = r p ∧ φV (toUV n p) = φ p) ∧
      (∀ i, ∀ u ∈ Ico uIn 0,
        X1 i (u,b0vC n Λ u) = X2 i (u,b0vC n Λ u) ∧
        partialU RI (X1 i) (u,b0vC n Λ u) = partialU R (X2 i) (u,b0vC n Λ u) ∧
        partialV RI (X1 i) (u,b0vC n Λ u) = partialV R (X2 i) (u,b0vC n Λ u)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j φV) ∧
        Reg41Ext RV (coneC0minus uIn) (reg41PureVWord RV j l)) ∧
      (∀ p ∈ RV,
        C_I⁻¹* |p.1| ≤ rV p ∧ rV p ≤ C_I* |p.1| ∧
        C_I⁻¹*(|p.1|^(q+2)+|p.2|^(2*N-1)) ≤ dV rV p ∧
        dV rV p ≤ C_I*(|p.1|^(q+2)+|p.2|^(2*N-1)) ∧
        C_I⁻¹* |p.1|^q ≤ ΩV p ∧ ΩV p ≤ C_I* |p.1|^q ∧
        |dU φV p-b0c n/(|p.1|)| ≤ C_I* |p.1|^(1-b0alpha n) ∧
        |dU l p| ≤ C_I* |p.1|^(-1 : ℝ) ∧
        |rV p - -p.1/2| ≤ C_I* |p.1|^(q+2) ∧
        |dU rV p+1/2| ≤ C_I* |p.1|^2 ∧
        |dU (dU rV) p| ≤ C_I* |p.1| ∧
        |dU (dU (dV rV)) p| ≤ C_I* |p.1|^q ∧
        |dV φV p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(1/2) : ℝ) + |p.1| ^ (q+1)) ∧
        |dU (dV φV) p| ≤ C_I * (|p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ) + |p.1| ^ q) ∧
        |dV l p| ≤ C_I * (|p.1| ^ (q+1) + |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dV (dV rV) p| ≤ C_I * (|p.1| ^ (2*q+3) +
          |p.1| ^ (q+2) * |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-2)) ∧
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C_I * (|p.2| ^ (N-2) + |p.1| ^ (2*q+5/2)) ∧
        |dU (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (-(3/2) : ℝ) * |p.2| ^ (N-2) + |p.1| ^ (2*q+1)) ∧
        |dU (dV l) p| ≤ C_I * (|p.1| ^ q + |p.2| ^ (N-1) * |p.1| ^ (-(3/2) : ℝ)) ∧
        |dV (dV l) p| ≤ C_I * (|p.1| ^ (2*q+2) + |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ)) ∧
        |dU (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (2*q+2) +
          |p.2| ^ (N-1) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+1)) ∧
        |dV (dV (dV rV)) p| ≤ C_I * (|p.1| ^ (3*q+4) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (2*N-3)) ∧
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤ C_I * (|p.1| ^ (3*q+7/2) + |p.2| ^ (N-3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) * |p.1| ^ (q+3/2)) ∧
        |dV (dV (dV l)) p| ≤ C_I * (|p.1| ^ (3*q+3) +
          |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3) * |p.1| ^ (-(1/2) : ℝ)) ∧
        |dV (dV (dV (dV rV))) p| ≤ C_I * (|p.1| ^ (4*q+5) +
          |p.1| ^ (q+2) * |p.2| ^ (N-2) * |uC p.2| ^ (-(1/2) : ℝ) + |p.2| ^ (N-3))) ∧
      (∀ p ∈ R,
        |partialV R r p - dvRA (b0c n) Λ p| ≤
          C_I*(|dvRA (b0c n) Λ p| * |p.1|^(2-b0alpha n))) ∧
      (∀ p ∈ R,
        |φa p-(-b0c n*Real.log (-p.1)+2*b0c n*Real.log 2)| ≤
          C_I* |p.1|^(2-b0alpha n)) ∧
      EqOn φa φ (B0.curveC n Λ uIn) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n (b0c n) Λ uIn p.1 p.2;
        let ψV := partialV E ψ;
        (∫ W in b0VC n Λ p.1..p.2, ψV (p.1,W)^2) +
          (∫ u in p.1..uC p.2, ∫ W in b0VC n Λ u..p.2,
            |u|⁻¹*ψV (u,W)^2) ≤
          |p.1|^(2+(4*N-1)/(8*N^2)))) := by
  have hc : b0c n^2 = (2*(n:ℝ)-1)/(2*n) := by
    rw [b0Par_c_sq n hn]
    have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    field_simp
  obtain ⟨A,hA,UB,hUB,CB,hCB,HB⟩ := RiiOwnerB.bootstrapClosureII n hn Λ hΛ
  obtain ⟨UP,hUP,CP,hCP,HP⟩ := Prio4.pointwiseII n hn Λ hΛ A hA
  obtain ⟨U0,hU0,C0,hC0,H0⟩ := RiiOwnerB.riiC0B_of_centerData n hn Λ hΛ A hA
  obtain ⟨US,hUS,CS,hCS,HS⟩ := Prio3.dV3Phi n hn Λ hΛ A hA
  obtain ⟨UL,hUL,CL,hCL,HL⟩ := Prio3.dV3LapseCancellation n hn Λ hΛ A hA
  obtain ⟨UA,hUA,CA,hCA,HA⟩ :=
    RiiOwnerA.dvPhiALeadingAsymptotic_curveData_fixedC n hn Λ hΛ A hA (b0c n) hc
  obtain ⟨UT,hUT,_,HT⟩ := b0_source_cutoff n Λ hΛ
  obtain ⟨U,hU,HU⟩ := RiiOwnerA.common_positive_cutoff [UB,UP,U0,US,UL,UA,UT] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  let C := CB+CP+C0+CA
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : CB ≤ C := by dsimp [C]; linarith
  have hPC : CP ≤ C := by dsimp [C]; linarith
  have h0C : C0 ≤ C := by dsimp [C]; linarith
  have hAC : CA ≤ C := by dsimp [C]; linarith
  have hCiP : C⁻¹ ≤ CP⁻¹ := inv_anti₀ hCP hPC
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn
  have huB : uIn ∈ Ico (-UB) 0 := ⟨by linarith [huIn.1,HU UB (by simp)],huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by linarith [huIn.1,HU UP (by simp)],huIn.2⟩
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by linarith [huIn.1,HU U0 (by simp)],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith [huIn.1,HU US (by simp)],huIn.2⟩
  have huL : uIn ∈ Ico (-UL) 0 := ⟨by linarith [huIn.1,HU UL (by simp)],huIn.2⟩
  have huA : uIn ∈ Ico (-UA) 0 := ⟨by linarith [huIn.1,HU UA (by simp)],huIn.2⟩
  have huT : |uIn| ≤ UT := by rw [abs_of_neg huIn.2]; linarith [huIn.1,HU UT (by simp)]
  have hP1 := HT uIn huT
  obtain ⟨_,Ω,r,φ,hSol,hData,hSolI,hDataI,hCurve,hSm,_,_,hBoot⟩ := HB (b0c n) hc uIn huB
  change IsDoubleNullSolution 2 Λ (b0D uIn) Ω r φ at hSol
  change HasCenterData (b0D uIn) (phiCenterLog (b0c n)) Ω r φ at hData
  have hall := RiiOwnerC.solution_all_orders hSol hSm
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hRII := hyp51_frozen_region hn Λ uIn
  have hRV := (hyp51_frozen_chart hn Λ uIn).1
  have hID : B0.regionI n Λ uIn ⊆ b0D uIn := by
    intro p hp
    exact ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (b0vC_neg n hΛ hp.2.1)⟩
  have hIID : B0.regionII n Λ uIn ⊆ b0D uIn := by
    intro p hp
    exact ⟨hp.1,(glue_curve_gap hΛ huIn.2 hP1 p.1 ⟨hp.1,hp.2.1⟩).le.trans hp.2.2.1,hp.2.2.2⟩
  obtain ⟨hdI,hdII,_⟩ := glue_physical_domains hΛ huIn.2 hP1
  have hsI := fun k hk => Model2.isDoubleNullSolution_mono (hall k hk) hID hdI.unique
  have hsII := fun k hk => Model2.isDoubleNullSolution_mono (hall k hk) hIID hdII.unique
  let ΩV : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
  let rV : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
  let φV : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
  have hsV (k : ℕ) (hk : 2 ≤ k) : IsDoubleNullSolution k Λ
      (toUV n '' B0.regionII n Λ uIn) ΩV rV φV := by
    rw [hRV]
    apply RiiOwnerB.regionII_source_chart_solution (by omega : 1 ≤ n) k
    simpa only [← hRII] using hsII k hk
  have hpt := HP (b0c n) hc uIn huP Ω r φ hSol hData hCurve
  have hzero := H0 (b0c n) hc uIn hu0 Ω r φ hSol hData hCurve
  have hthird := HS (b0c n) hc uIn huS Ω r φ hSol hData hCurve
  have hlthird := HL (b0c n) hc uIn huL Ω r φ hSol hData hCurve
  have happrox := HA uIn huA Ω r φ hSolI hCurve
  have hp3 := (hsV 3 (by norm_num)).2.2.2.2.1
  have hl3 := (hsV 3 (by norm_num)).2.2.1.log
    (fun p hp => ((hsV 3 (by norm_num)).2.2.2.2.2.1 p hp).ne')
  have hPureP := RiiOwnerC.pureV_extensions_of_third hn hc hΛ
    (by simpa only [← hRV] using (hsV 3 (by norm_num)).2.1)
    (by simpa only [← hRV] using hp3.of_le (by norm_num)) hthird.2
  have hPureL := RiiOwnerC.pureV_extensions_of_third hn hc hΛ
    (by simpa only [← hRV] using (hsV 3 (by norm_num)).2.1)
    (by simpa only [← hRV] using hl3.of_le (by norm_num)) hlthird.2.1
  have hinv (p : ℝ × ℝ) (hp : p ∈ B0.regionII n Λ uIn) :
      Eiib299.chartW n (toUV n p) = p := by
    simp only [Eiib299.chartW,toUV,show b0Vchart n p.2 = coordV n p.2 from rfl,
      SmallB151.negPow_coordV (by omega : 1 ≤ n) hp.2.2.2.le,Prod.mk.eta]
  have hchart : ∀ p ∈ B0.regionII n Λ uIn,
      ΩV (toUV n p) = 2*(n:ℝ)*|b0Vchart n p.2|^(2*(n:ℝ)-1)*Ω p ∧
      rV (toUV n p) = r p ∧ φV (toUV n p) = φ p := by
    intro p hp
    change _*Ω (Eiib299.chartW n (toUV n p)) = _ ∧
      r (Eiib299.chartW n (toUV n p)) = _ ∧ φ (Eiib299.chartW n (toUV n p)) = _
    rw [hinv p hp]
    exact ⟨rfl,rfl,rfl⟩
  have eU (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (b0D uIn))
      (p : ℝ × ℝ) (hp : p ∈ B0.regionII n Λ uIn) :
      partialU (B0.regionII n Λ uIn) f p = partialU (b0D uIn) f p :=
    Model2.partialU_subset hIID hdII.unique hp (hf.differentiableOn one_ne_zero p (hIID hp))
  have eV (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (b0D uIn))
      (p : ℝ × ℝ) (hp : p ∈ B0.regionII n Λ uIn) :
      partialV (B0.regionII n Λ uIn) f p = partialV (b0D uIn) f p :=
    Model2.partialV_subset hIID hdII.unique hp (hf.differentiableOn one_ne_zero p (hIID hp))
  have hsmX : ∀ i : Fin 3, ContDiffOn ℝ 1 (![φ,fun p => Real.log (Ω p),r] i) (b0D uIn) := by
    intro i
    fin_cases i
    · exact hSm.2.2.of_le (by simp)
    · exact (hSm.1.of_le (by simp)).log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
    · exact hSm.2.1.of_le (by simp)
  have heMatch : let X : Fin 3 → ℝ × ℝ → ℝ := ![φ,fun p => Real.log (Ω p),r]
      ∀ i, ∀ u ∈ Ico uIn 0,
      X i (u,b0vC n Λ u) = X i (u,b0vC n Λ u) ∧
      partialU (B0.regionI n Λ uIn) (X i) (u,b0vC n Λ u) =
        partialU (B0.regionII n Λ uIn) (X i) (u,b0vC n Λ u) ∧
      partialV (B0.regionI n Λ uIn) (X i) (u,b0vC n Λ u) =
        partialV (B0.regionII n Λ uIn) (X i) (u,b0vC n Λ u) := by
    intro X i u hu
    have hpI : (u,b0vC n Λ u) ∈ B0.regionI n Λ uIn :=
      ⟨hu.1,hu.2,(glue_curve_gap hΛ huIn.2 hP1 u hu).le,le_rfl⟩
    have hpII : (u,b0vC n Λ u) ∈ B0.regionII n Λ uIn :=
      ⟨hu.1,hu.2,le_rfl,b0vC_neg n hΛ hu.2⟩
    have hd := (hsmX i).differentiableOn one_ne_zero _ (hID hpI)
    exact ⟨rfl,(Model2.partialU_subset hID hdI.unique hpI hd).trans (eU (X i) (hsmX i) _ hpII).symm,
      (Model2.partialV_subset hID hdI.unique hpI hd).trans (eV (X i) (hsmX i) _ hpII).symm⟩
  have hcI : HasCenterData (B0.regionI n Λ uIn) (phiCenterLog (b0c n)) Ω r φ := by
    simpa only [hRI] using hDataI
  have h31 : ( let RI := B0.regionI n Λ uIn;
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω r φ) ∧
      ContDiffOn ℝ ∞ Ω RI ∧ ContDiffOn ℝ ∞ r RI ∧ ContDiffOn ℝ ∞ φ RI ∧
      HasCenterData RI (phiCenterLog (b0c n)) Ω r φ ∧
      (∀ t ∈ Ico uIn 0, (t,t) ∈ RI) ∧
      (∀ p ∈ RI, p.1 = p.2 → partialU RI r p = -(1/2) ∧
        hawkingMass Λ RI Ω r p = 0)) := by
    refine ⟨hsI,hSm.1.mono hID,hSm.2.1.mono hID,hSm.2.2.mono hID,hcI,?_,?_⟩
    · intro t ht
      exact ⟨ht.1,ht.2,le_rfl,(glue_curve_gap hΛ huIn.2 hP1 t ht).le⟩
    · intro p hp he
      have hRIK : B0.regionI n Λ uIn = Ri211.regionK (b0c n^2) (b0K n Λ) uIn := by
        ext q
        simp only [B0.regionI,Ri211.regionK,b0vC]
        ring_nf
      have hs := hsI 2 le_rfl
      rw [hRIK] at hs hcI hp ⊢
      exact B0in286.b0In31_centerGauge (sq_nonneg _) (b0K_pos n hΛ) huIn.2 hP1 hs hcI p hp he
  have hTable : (      let D := toUV n '' B0.regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let _dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => ΩV p / dV rV p
      let logQ := fun p => Real.log (ΩV p)
(∀ p ∈ D,
        -- `C0 estimates II`
        C⁻¹ * |p.1| ≤ rV p ∧ rV p ≤ C * |p.1| ∧
        C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV rV p ∧
        dV rV p ≤ C * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ ΩV p ∧ ΩV p ≤ C * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φV leading asymptotic`
        |dU φV p - (b0c n / |p.1|)| ≤ C * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φV II`
        |dV φV p| ≤ C * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φV) p| ≤ C * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 rV II`
        |dV (dV rV) p| ≤ C * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU rV) p| ≤ C * |p.1| ∧
        -- `bound for dV2 φV II`
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φV)) p| ≤
          C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of rV II`
        |dU (dU (dV rV)) p| ≤ C * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV rV)) p| ≤ C * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 rV II`
        |dV (dV (dV rV)) p| ≤ C * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φV II`
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤
          C * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 rV II`
        |dV (dV (dV (dV rV))) p| ≤ C * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3)))) := by
    apply b0In41_table_mono hCP hPC
    simpa only [← hRV,show alphaC (b0c n) = b0alpha n from rfl, b0vOfV,
      show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by push_cast; rfl,Real.rpow_natCast,ΩV,rV,φV] using hpt
  refine ⟨Ω,r,φ,ΩV,rV,φV,hTable,h31,?_⟩
  dsimp only
  refine ⟨hsII,hsV,hchart,heMatch,?_,?_,?_,?_,?_,?_⟩
  · intro j hj hj3
    simpa only [hRV,RiiOwnerC.b0Cone_eq_coneC0Minus,Reg41Ext] using
      And.intro (hPureP j hj hj3) (hPureL j hj hj3)
  · intro p hp
    have hp' := hRV ▸ hp
    obtain ⟨r1,r2,_,_,v1,v2,o1,o2,pu,pv,puv,lu,lv,rvv,ruu,pvv,puvv,luv,lvv,ruuv,ruvv,rvvv,pvvv,lvvv,rvvvv⟩ := hpt p hp'
    have hlo {x y : ℝ} (hx : 0 ≤ x) (hy : CP⁻¹*x ≤ y) : C⁻¹*x ≤ y :=
      (mul_le_mul_of_nonneg_right hCiP hx).trans hy
    have hup {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ CP*x) : y ≤ C*x :=
      hy.trans (mul_le_mul_of_nonneg_right hPC hx)
    have hlowR : C⁻¹*|p.1| ≤ rV p := hlo (abs_nonneg _) r1
    obtain ⟨q,hq,heq⟩ := hp
    subst p
    have hB := hBoot q (hRII ▸ hq)
    obtain ⟨_,_,_,hrerr,_,_,_,_,_,_,_,_,_,_,_⟩ := hB
    have herr : |rV (toUV n q) - -q.1/2| ≤ C*|q.1|^(b0c n^2+2) := by
      rw [(hchart q hq).2.1]
      simpa only [neg_div,sub_neg_eq_add] using
        hrerr.trans (mul_le_mul_of_nonneg_right hBC (by positivity))
    have hru := (hzero.1 (toUV n q) (hRV ▸ mem_image_of_mem _ hq)).2.2.2.2.1
    have hru' : |partialU (toUV n '' B0.regionII n Λ uIn) rV (toUV n q)+1/2| ≤ C*|q.1|^2 := by
      simpa only [← hRV,Real.rpow_natCast,toUV,rV] using
        hru.trans (mul_le_mul_of_nonneg_right h0C (sq_nonneg _))
    simp only [← hRV,show alphaC (b0c n) = b0alpha n from rfl] at *
    exact ⟨hlowR,hup (by positivity) r2,hlo (by positivity) v1,hup (by positivity) v2,
      hlo (by positivity) o1,hup (by positivity) o2,hup (by positivity) pu,hup (by positivity) lu,
      herr,hru',hup (by positivity) ruu,hup (by positivity) ruuv,
      hup (by positivity) pv,hup (by positivity) puv,
      hup (by positivity) ((le_add_of_nonneg_right (abs_nonneg _)).trans lv),
      hup (by positivity) rvv,hup (by positivity) pvv,hup (by positivity) puvv,
      hup (by positivity) luv,hup (by positivity) lvv,hup (by positivity) ruvv,
      hup (by positivity) rvvv,hup (by positivity) pvvv,hup (by positivity) lvvv,hup (by positivity) rvvvv⟩
  · intro p hp
    obtain ⟨_,_,_,_,_,_,_,_,⟨e,he,heq⟩,_⟩ := hBoot p (hRII ▸ hp)
    change partialV (b0D uIn) r p = _ at heq
    rw [eV r (hSm.2.1.of_le (by simp)) p hp,heq]
    have he' := mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right hBC (by positivity)))
      (abs_nonneg (dvRA (b0c n) Λ p))
    rw [show dvRA (b0c n) Λ p*(1+e)-dvRA (b0c n) Λ p = dvRA (b0c n) Λ p*e by ring,abs_mul]
    simpa only [mul_left_comm,show alphaC (b0c n) = b0alpha n from rfl] using he'
  · intro p hp
    have H := (happrox p (hRII ▸ hp)).2.1
    simpa only [← hRI,← hyp51_frozen_curve hn,show alphaC (b0c n) = b0alpha n from rfl] using
      H.trans (mul_le_mul_of_nonneg_right hAC (by positivity))
  · intro p hp
    have he : p.2 = b0vC n Λ p.1 := hp.2.2
    have hpEq : p = (p.1,b0vC n Λ p.1) := Prod.ext rfl he
    rw [hpEq]
    simp only [phiA,← hyp51_frozen_curve hn,intervalIntegral.integral_same,add_zero]
  · intro p hp
    obtain ⟨q,hq,heq⟩ := hp
    subst p
    have H := (hBoot q (hRII ▸ hq)).2.2.2.2.2.2.2.2.2.1
    have hh := H.trans (show (1/2:ℝ)*|q.1|^(Riia291.delta1 n) ≤ |q.1|^(Riia291.delta1 n) by
      nlinarith [Real.rpow_nonneg (abs_nonneg q.1) (Riia291.delta1 n)])
    simpa only [Riia291.delta1,Riia291.regionIntegral,← hRI,← hyp51_frozen_curve hn,
      show b0Vchart n = coordV n from rfl,show alphaC (b0c n) = b0alpha n from rfl,
      Eiib299.chartW,toUV,Prod.mk.eta,φV,b0VC] using hh

end CriticalCollapse.B0ChainC
