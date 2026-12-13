module

public import CriticalCollapse.Proofs.ExtOwnerA.LapseData
public import CriticalCollapse.Proofs.ExtOwnerA.Restriction
public import CriticalCollapse.Proofs.P5a288.Characteristic
public import CriticalCollapse.Proofs.P5a288.PositiveCone
public import CriticalCollapse.Proofs.P5a288.Energies

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set P5a288

/-- Graph node P5IMP-A2 (P51-P52-IMPROVE §2.4): source assembly on a
nondegenerate bootstrap rectangle of the actual auxiliary development.
The full PA conclusion is retained here for subsequent instantiation by
its landed export. All scalar flux, jet and edge inputs are derived. -/
theorem lapse_on_bootstrap_rectangle (n k : ℕ) (Λ κ C_H C_PA : ℝ)
    (hk : 2 ≤ k) (hCH : 0 ≤ C_H) (hPA : 0 ≤ C_PA) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (uIn ε T S : ℝ), 0 < ε → ε < -uIn → |uIn| ≤ 1 →
    0 < T → T ≤ 1 → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    ∀ y : ℝ → ℝ, ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) →
    y 0 = b.radius (-ε,0) →
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 →
    ∀ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    ∀ a ∈ Icc uIn (-ε), ∀ t ∈ Icc 0 T, a < -ε → 0 < t →
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let w := Elem.b0c n^2+1
    Icc a (-ε) ×ˢ Icc 0 t ⊆ m.domain →
    (hP52GPA : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t,
      |partialV m.domain m.radius (u,V)-(κ/2)*|u|^(w+1)| ≤ C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
      |m.radius (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
      |u|/4 ≤ m.radius (u,V) ∧ m.radius (u,V) ≤ |u| ∧
      (∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)| ≤ C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
        |((partialV m.domain)^[i] m.radius) (u,V)-((partialV B)^[i] b.radius) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
      (C_PA⁻¹*|u|^(w-1) ≤ m.lapse (u,V) ∧ m.lapse (u,V) ≤ C_PA*|u|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
        |((partialV m.domain)^[j] (fun p => Real.log (m.lapse p))) (u,V)| ≤ C_PA*|u|^((j:ℝ)*w)) ∧
      |partialU m.domain m.radius (u,V)+1/2| ≤ C_PA*|u|^w ∧
      (∀ i ≤ k-1,
        |partialU m.domain ((partialV m.domain)^[i] m.radius) (u,V)-
          partialU B ((partialV B)^[i] b.radius) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w))) →
    (∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar)
        (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) →
    ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 t, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
        ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ C*V*|u|^(((i:ℝ)+1)*w) := by
  let w := Elem.b0c n^2+1
  let R := C_PA+C_H+1
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hPR : C_PA ≤ R := by dsimp [R]; linarith
  obtain ⟨C,hC,hbound⟩ := lapse_improvement_from_taylor_flux k w Λ C_H R hk
    (by dsimp [w]; nlinarith [sq_nonneg (Elem.b0c n)]) hCH hR
  refine ⟨C,hC,?_⟩
  intro uIn ε T S hε hεin huIn hT hT1 hS b y hy hy0 hy1 m a ha t ht hat htpos
  dsimp only
  intro hrect hp hA4
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  let Q := Icc a (-ε) ×ˢ Icc 0 t
  let c := fun j u => ((partialV B)^[j] b.scalar) (u,0)
  let d := Data223.backgroundJet S ε (fun p => Real.log (b.lapse p))
  have hab : uIn < -ε := by linarith
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hat).prod (uniqueDiffOn_Icc htpos)
  have hsol := Model2.isDoubleNullSolution_mono m.solution hrect hQ
  have husub : Icc a (-ε) ⊆ Icc uIn (-ε) := Icc_subset_Icc ha.1 le_rfl
  have hVsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have htrace := Bt233.development_traces b.solution hS hy0 m
  have hr0 : ∀ u ∈ Icc uIn (-ε), 0 < b.radius (u,0) := by
    intro u hu
    rw [← (htrace.1 u hu).1]
    exact m.positive (u,0) (m.contains (Or.inr ⟨hu,rfl⟩)) (by simp)
  have hren := renormalizedField_of_positiveCone hε hεin hT hS b.solution hr0 hy hy0 hy1 m
  have hc : ∀ j ≤ k, DifferentiableOn ℝ (c j) (Icc a (-ε)) :=
    fun j hj => (hren.1 j hj).mono husub
  have hDI : m.domain ⊆ Icc uIn (-ε) ×ˢ (univ : Set ℝ) := fun p hp => ⟨(m.sub hp).1,mem_univ _⟩
  have hQI : Q ⊆ Icc a (-ε) ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1,mem_univ _⟩
  have heq : Ren227.renormalizedScalarField k B b.scalar m.scalar =
      fun p => m.scalar p-Ren227.taylorVPart k c 0 p := by
    funext p
    rw [Ren227.taylorVPart_eq]
    rfl
  have hphiJets : ∀ u ∈ Icc uIn (-ε), ∀ j ≤ k,
      ((partialV m.domain)^[j] m.scalar) (u,0) = c j u := by
    intro u hu j hj
    have hz := (hren.2.2 u hu).2 j hj
    rw [heq,Ren227.iterate_partialV_sub_taylor hDI m.solution.2.1
      m.solution.2.2.2.2.1 c hren.1 hj
      (show (u,0) ∈ m.domain from m.contains (Or.inr ⟨hu,rfl⟩))] at hz
    dsimp only at hz
    rw [Ren227.taylorVPart_zero k c hj u] at hz
    exact sub_eq_zero.mp hz
  have hlogreg := m.solution.2.2.1.log (fun p hp => (m.solution.2.2.2.2.2.1 p hp).ne')
  have hnorm (f : ℝ × ℝ → ℝ) (j : ℕ) (hf : ContDiffOn ℝ j f m.domain)
      (p : ℝ × ℝ) (hp : p ∈ Q) : ((partialV Q)^[j] f) p = ((partialV m.domain)^[j] f) p :=
    normal_jet_subset j hrect m.solution.2.1 hQ hf hp
  have hx (u : ℝ) (hu : u ∈ Icc a (-ε)) : 0 < |u| ∧ |u| ≤ 1 := by
    have hu0 : u < 0 := by linarith [hu.2]
    have huIn0 : uIn < 0 := by linarith
    refine ⟨abs_pos.mpr hu0.ne,?_⟩
    rw [abs_of_neg hu0,abs_of_neg huIn0] at *
    linarith [(husub hu).1]
  have ha1 : |a| ≤ 1 := (hx a ⟨le_rfl,hat.le⟩).2
  have hres := hbound a (-ε) t w m.lapse m.radius m.scalar c d hat (neg_neg_of_pos hε) ha1
    htpos (ht.2.trans hT1) le_rfl hsol
    (fun u hu V hV => ⟨(hp u hu V hV).2.2.1,(hp u hu V hV).2.2.2.1⟩)
    (by
      intro u hu V hV j hj hjk
      rw [hnorm m.radius j (m.solution.2.2.2.1.of_le (by exact_mod_cast (show j ≤ k+1 by omega))) (u,V) ⟨hu,hV⟩]
      have hj' : j-1+1 = j := by omega
      have hjc : ((j-1:ℕ):ℝ)+1 = (j:ℝ) := by exact_mod_cast hj'
      have hh := ((hp u hu V hV).2.2.2.2.1 (j-1) (by omega)).1
      rw [hj',hjc] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hPR (by positivity)))
    (by
      intro u hu V hV j hj
      rw [mixed_jet_subset j hrect m.solution.2.1 hQ
        (m.solution.2.2.2.1.of_le (by exact_mod_cast (show j+1 ≤ k+1 by omega))) ⟨hu,hV⟩]
      have hinc := (hp u hu V hV).2.2.2.2.2.2.2.2 j hj
      have hb := b.radiusMixedJets u (husub hu) j (by omega)
      have hw : 0 ≤ w := by dsimp [w]; positivity
      have hwgt : |u|^(((j:ℝ)+1)*w) ≤ |u|^((j:ℝ)*w) :=
        Real.rpow_le_rpow_of_exponent_ge (hx u hu).1 (hx u hu).2 (by nlinarith)
      have hinc' : C_PA*V*|u|^(((j:ℝ)+1)*w) ≤ C_PA*|u|^((j:ℝ)*w) := by
        calc
          _ ≤ C_PA*1*|u|^((j:ℝ)*w) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hV.2.trans (ht.2.trans hT1)) hPA) hwgt (by positivity) (by positivity)
          _ = _ := by ring
      have hh := abs_add_le
        (partialU m.domain ((partialV m.domain)^[j] m.radius) (u,V)-partialU B ((partialV B)^[j] b.radius) (u,0))
        (partialU B ((partialV B)^[j] b.radius) (u,0))
      rw [sub_add_cancel] at hh
      have hsum : C_PA+C_H ≤ R := by dsimp [R]; linarith
      nlinarith [hh,hinc,hb,hinc',mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg (abs_nonneg u) ((j:ℝ)*w))])
    (by
      intro u hu V hV
      exact (hp u hu V hV).2.2.2.2.2.1.2.trans (mul_le_mul_of_nonneg_right hPR (by positivity)))
    (by
      intro u hu V hV j hj hjk
      rw [hnorm _ j (hlogreg.of_le (by exact_mod_cast (show j ≤ k by omega))) (u,V) ⟨hu,hV⟩]
      exact ((hp u hu V hV).2.2.2.2.2.2.1 j hj hjk).trans
        (mul_le_mul_of_nonneg_right hPR (by positivity)))
    hc (fun u hu => b.scalarJets u (husub hu))
    (by
      intro u hu j hj
      rw [hnorm m.scalar j (m.solution.2.2.2.2.1.of_le (by exact_mod_cast hj)) (u,0) ⟨hu,le_rfl,htpos.le⟩]
      exact hphiJets u (husub hu) j hj)
    (by
      intro u hu
      rw [Model2.partialU_subset hrect hQ (show (u,0) ∈ Q from ⟨hu,le_rfl,htpos.le⟩)
        (m.solution.2.2.2.2.1.differentiableOn (by exact_mod_cast (show k ≠ 0 by omega)) (u,0)
          (m.contains (Or.inr ⟨husub hu,rfl⟩)))]
      have hm := Pa236.p52gPa_bottom_mixedJets (k := 0) hab b.solution.2.1 m.solution.2.1
        (fun u hu => show (u,0) ∈ B from ⟨hu,by constructor <;> linarith⟩)
        (fun u hu => show (u,0) ∈ m.domain from m.contains (Or.inr ⟨hu,rfl⟩))
        (b.solution.2.2.2.2.1.of_le (by exact_mod_cast (show 0+1 ≤ k by omega)))
        (m.solution.2.2.2.2.1.of_le (by exact_mod_cast (show 0+1 ≤ k by omega)))
        (fun u hu j hj => hphiJets u hu j (by omega)) u (husub hu) 0 le_rfl
      simp only [Function.iterate_zero_apply] at hm
      rw [hm]
      have hb := b.scalarMixedJets u (husub hu) 0 (by omega)
      rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hab) b.solution.2.1
        (b.solution.2.2.2.2.1.of_le (by exact_mod_cast (show 0+1 ≤ k by omega)))
        (show (u,0) ∈ B from ⟨husub hu,by constructor <;> linarith⟩)] at hb
      simpa only [Function.iterate_zero_apply,Nat.cast_zero,zero_mul,zero_sub] using hb)
    (by
      intro j hj hjk
      dsimp only [d]
      rw [Data223.backgroundJet_eq_partialV hab hS b.solution.2.1
        ((b.solution.2.2.1.log (fun p hp => (b.solution.2.2.2.2.2.1 p hp).ne'))) hjk]
      exact b.logLapseJets (-ε) ⟨hab.le,le_rfl⟩ j hj hjk)
    (fun V hV => (htrace.2 V (hVsub hV)).2.1)
    (by
      intro u hu V hV i hi
      have he (s : ℝ) (hs : s ∈ Icc 0 V) :
          ((partialV Q)^[i+1] (fun p => m.scalar p-Ren227.taylorVPart k c 0 p)) (u,s) =
          ((partialV m.domain)^[i+1] (Ren227.renormalizedScalarField k B b.scalar m.scalar)) (u,s) := by
        have hpQ : (u,s) ∈ Q := ⟨hu,hs.1,hs.2.trans hV.2⟩
        rw [heq,Ren227.iterate_partialV_sub_taylor hQI hQ hsol.2.2.2.2.1 c hc (by omega) hpQ,
          Ren227.iterate_partialV_sub_taylor hDI m.solution.2.1 m.solution.2.2.2.2.1 c hren.1 (by omega) (hrect hpQ)]
        dsimp only
        rw [hnorm m.scalar (i+1) (m.solution.2.2.2.2.1.of_le (by exact_mod_cast (show i+1 ≤ k by omega))) (u,s) hpQ]
      have hh := (outgoing_flux_le_energyV m.domain _ hu.2 hV.1 i).trans (hA4 u hu V hV i hi)
      apply le_trans _ hh
      apply le_of_eq
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hV.1] at hs
      dsimp only
      rw [he s hs])
  have hbottom := Pa236.p52gPa_development_bottomJets hεin hT hS b.solution hr0 hy hy0 hy1 m
  intro u hu V hV i hi
  have hh := hres.1 u hu V hV i hi
  rw [hnorm _ i (hlogreg.of_le (by exact_mod_cast (show i ≤ k by omega))) (u,V) ⟨hu,hV⟩,
    hnorm _ i (hlogreg.of_le (by exact_mod_cast (show i ≤ k by omega))) (u,0) ⟨hu,le_rfl,htpos.le⟩,
    (hbottom u (husub hu)).2 i (by omega)] at hh
  exact hh

end CriticalCollapse.ExtOwnerA
