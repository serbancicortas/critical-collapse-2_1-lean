module

public import CriticalCollapse.Proofs.ExtOwnerB.AuxiliaryLanded
public import CriticalCollapse.Proofs.ExtOwnerC.CharacteristicCarrier
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyDevelopment
public import CriticalCollapse.Proofs.C3Fwd.RadiusEvolution

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio5
open Set P51x289 P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region, family
construction (main-2026-12-04.tex L1948–1968,L1985–1988): the proved
auxiliary existence theorem supplies the actual family on the full
rectangles, with its prescribed characteristic data. Thresholds are fixed
before the background and epsilon. This is a carrier construction, not
a replacement for the auxiliary node's quantitative conclusion. -/
theorem exteriorAuxiliaryFamily_exists
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ a T : ℝ, |a| ≤ U → a < 0 → 0 < T → T ≤ Vstar →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    Nonempty (ExteriorAuxiliaryFamily B T) := by
  classical
  let H := max C_H (C_H*(κ/2))
  have hH : 1 ≤ H := hCH.trans (le_max_left _ _)
  have hCHp : 0 < C_H := by linarith
  obtain ⟨hδ₁,hδ₁₂,hδ₂⟩ := Bt233.bootstrap_exponents n hn
  obtain ⟨Cw,Clow,Cdu,Ctop,Clapse,Cr,C_PA,U,Vstar,
    _hCw,_hlow,_hdu,_htop,_hlapse,_hr,_hPA,hU,_hU1,hVstar,_hV1,haux⟩ :=
    ExtOwnerB.mainPropositionAuxiliaryExteriorRegion n k hn hk Λ κ H
      (1+Elem.b0c n^2/3) (1+2*Elem.b0c n^2/3) hΛ hκ hH hδ₁ hδ₁₂ hδ₂
  refine ⟨U,Vstar,hU,hVstar,?_⟩
  intro a T haU ha hT hTV B
  have hmember : ∀ ε : ℝ, ∃ ΩE rE φE : ℝ × ℝ → ℝ,
      0 < ε → ε < -a →
      IsDoubleNullSolution k Λ (exteriorAux a ε T) ΩE rE φE ∧
      (∀ p ∈ exteriorAux a ε T, 0 < rE p) ∧
      (∀ u ∈ Icc a (-ε), ΩE (u,0) = B.lapse (u,0) ∧
        rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0)) ∧
      (∀ V ∈ Icc 0 T, φE (-ε,V) = ∑ j ∈ Finset.range (k+1),
        V^j/(Nat.factorial j:ℝ)*((partialV B.domain)^[j] B.scalar) (-ε,0)) ∧
      (∀ V ∈ Icc 0 T, Real.log (ΩE (-ε,V)) = ∑ j ∈ Finset.range (k+1),
        V^j/(Nat.factorial j:ℝ)*((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (-ε,0)) ∧
      (∀ V ∈ Icc 0 T,
        partialV (exteriorAux a ε T) (partialV (exteriorAux a ε T) rE) (-ε,V) =
          partialV (exteriorAux a ε T) (fun p => Real.log (ΩE p)) (-ε,V)*
            partialV (exteriorAux a ε T) rE (-ε,V) -
          rE (-ε,V)*(partialV (exteriorAux a ε T) φE (-ε,V))^2) ∧
      partialV (exteriorAux a ε T) rE (-ε,0) = partialV B.domain B.radius (-ε,0) := by
    intro ε
    by_cases hadm : 0 < ε ∧ ε < -a
    · obtain ⟨hε,hεin⟩ := hadm
      have hab : a < -ε := by linarith
      obtain ⟨S,hS,hsub⟩ := B.collar (-ε) ⟨hab.le,neg_neg_of_pos hε⟩
      obtain ⟨b,hbl,hbr,hbf⟩ := ExtOwnerC.exteriorBackground_characteristicData B
        hε hεin hS hsub hCHp (le_max_left _ _) (le_max_right _ _)
      obtain ⟨y,m,_hy,hy0,hy1,_hR,hs,_hφ,_hl,_hrc,_hest,hPA,_⟩ :=
        haux a ε T S hε hεin haU hT hTV hS b
      have hdata := m.data
      simp only [hbl,hbr,hbf] at hdata hy0 hy1
      obtain ⟨hin,hout⟩ := Data223.auxiliaryDatum_traces (k := k) (S := S)
        (Ω2 := B.lapse) (φ := B.scalar) hy0
      have hleft (V : ℝ) (hV : V ∈ Icc 0 T) : (-ε,V) ∈ exteriorAux a ε T :=
        ⟨⟨hab.le,le_rfl⟩,hV⟩
      have hTaylor (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ k f B.domain) (V : ℝ) :
          Ode.taylorPoly k (Data223.backgroundJet S ε f) V =
            ∑ j ∈ Finset.range (k+1), V^j/(Nat.factorial j:ℝ)*((partialV B.domain)^[j] f) (-ε,0) := by
        unfold Ode.taylorPoly
        apply Finset.sum_congr rfl
        intro j hj
        rw [ExtOwnerC.exteriorBackground_jet_on_collar B hε hεin hS hsub hf j
          (by have := Finset.mem_range.mp hj; omega)]
        ring
      have houtdata (V : ℝ) (hV : V ∈ Icc 0 T) :=
        And.intro (hdata.1 (show (-ε,V) ∈ Geom.dataR a (-ε) 0 T from Or.inl ⟨by simp,hV⟩))
          (And.intro (hdata.2.1 (show (-ε,V) ∈ Geom.dataR a (-ε) 0 T from Or.inl ⟨by simp,hV⟩))
            (hdata.2.2 (show (-ε,V) ∈ Geom.dataR a (-ε) 0 T from Or.inl ⟨by simp,hV⟩)))
      refine ⟨m.lapse,m.radius,m.scalar,fun _ _ => ⟨hs,?_,?_,?_,?_,?_,?_⟩⟩
      · intro p hp
        have hh := (hPA p.1 hp.1 p.2 hp.2).2.2.1
        have hu : p.1 < 0 := hp.1.2.trans_lt (neg_neg_of_pos hε)
        exact (div_pos (abs_pos.mpr hu.ne) (by norm_num)).trans_le hh
      · intro u hu
        have hp : (u,0) ∈ Geom.dataR a (-ε) 0 T := Or.inr ⟨hu,by simp⟩
        have hh := And.intro (hdata.1 hp) (And.intro (hdata.2.1 hp) (hdata.2.2 hp))
        dsimp only at hh
        rw [hin u] at hh
        change m.lapse (u,0) = Real.exp (Real.log (B.lapse (u,0))) ∧
          m.radius (u,0) = B.radius (u,0) ∧ m.scalar (u,0) = B.scalar (u,0) at hh
        rwa [Real.exp_log (B.solution.2.2.2.2.2.1 _ (B.cone u
          ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩))] at hh
      · intro V hV
        have hh := (houtdata V hV).2.2
        dsimp only at hh
        rw [hout V] at hh
        change m.scalar (-ε,V) = Ode.taylorPoly k _ V at hh
        rwa [hTaylor _ B.solution.2.2.2.2.1 V] at hh
      · intro V hV
        have hh := (houtdata V hV).1
        dsimp only at hh
        rw [hout V] at hh
        change m.lapse (-ε,V) = Real.exp (Ode.taylorPoly k _ V) at hh
        rw [hh,Real.log_exp]
        exact hTaylor _ (B.solution.2.2.1.log
          (fun p hp => (B.solution.2.2.2.2.2.1 p hp).ne')) V
      · intro V hV
        exact C3Fwd.p53gDho_radius_constraint hs (hleft V hV)
      · have he := GGGou2.iterate_partialV_edge (uniqueDiffOn_Icc hT) hs.2.1
          (show -ε ∈ Icc a (-ε) from ⟨hab.le,le_rfl⟩) 1
          (hs.2.2.2.1.of_le (by exact_mod_cast (show 1 ≤ k+1 by omega))) 0 ⟨le_rfl,hT.le⟩
        simp only [Function.iterate_one,iteratedDerivWithin_one] at he
        have heq : EqOn (fun V => m.radius (-ε,V)) y (Icc 0 T) := by
          intro V hV
          have hh := (houtdata V hV).2.1
          dsimp only at hh
          rw [hout V] at hh
          exact hh
        change partialV (Icc a (-ε) ×ˢ Icc 0 T) m.radius (-ε,0) = _
        rw [he,derivWithin_congr heq (heq ⟨le_rfl,hT.le⟩),hy1]
        exact ExtOwnerC.exteriorBackground_jet_on_collar B hε hεin hS hsub
          (B.solution.2.2.2.1.of_le (by exact_mod_cast (show k ≤ k+1 by omega))) 1 (by omega)
    · refine ⟨0,0,0,?_⟩
      intro hε hεin
      exact (hadm ⟨hε,hεin⟩).elim
  choose ΩA rA φA hm using hmember
  exact ⟨{
    lapse := ΩA, radius := rA, scalar := φA,
    solution := fun ε hε hεin => (hm ε hε hεin).1,
    radius_pos := fun ε hε hεin => (hm ε hε hεin).2.1,
    incoming := fun ε hε hεin => (hm ε hε hεin).2.2.1,
    outgoing_scalar := fun ε hε hεin => (hm ε hε hεin).2.2.2.1,
    outgoing_lapse := fun ε hε hεin => (hm ε hε hεin).2.2.2.2.1,
    outgoing_radius := fun ε hε hεin => (hm ε hε hεin).2.2.2.2.2.1,
    radius_initial_jet := fun ε hε hεin => (hm ε hε hεin).2.2.2.2.2.2 }⟩

end CriticalCollapse.B0ChainARecovery.Prio5
