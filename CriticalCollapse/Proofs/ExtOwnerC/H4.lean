module

public import CriticalCollapse.Proofs.ExtOwnerC.WaveJetBound
public import CriticalCollapse.Proofs.ExtOwnerC.H9

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P51E3-H4: all mixed scalar
rows, through the classical top u-slice derivative, follow from the full
BASE conclusion and the equations. The coefficients precede the domain
and all fields, and no mixed estimate is assumed. -/
theorem p51e3H4_of_inputs (n k : ℕ) (Λ κ C_B : ℝ) (hC_B : 1 ≤ C_B) :
    ∃ K₄ : ℕ → ℝ, (∀ j, 0 < K₄ j) ∧ ∀ uIn V₀ : ℝ, uIn < 0 → 0 < V₀ →
    |uIn| ≤ min (1/2) ((4*C_B)^(-(1/(Elem.b0c n^2+1)))) →
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution k Λ (P51x289.exterior uIn V₀) Ω2 r φ →
    let D := P51x289.exterior uIn V₀
    let w := Elem.b0c n^2+1
    (hP51E3Base : ∀ p ∈ D,
      (C_B⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C_B*|Real.log (-p.1)|) ∧
      (C_B⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C_B*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C_B*|p.1|^((j:ℝ)*w)) ∧
      |r p+p.1/2| ≤ C_B*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C_B*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C_B*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C_B*|p.1|^((i:ℝ)*w+1)) ∧
      (C_B⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C_B*|p.1|^(w-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C_B*|p.1|^((j:ℝ)*w)))  →
    ∀ p ∈ D, ∀ j, 1 ≤ j → j ≤ k →
      HasDerivWithinAt (fun u => ((partialV D)^[j] φ) (u,p.2))
        (((partialV D)^[j-1] (Ode4.bn08PhiSource D r φ)) p) (Ico uIn 0) p.1 ∧
      |Cm232.mixedV (Ico uIn 0) D j φ p| ≤ K₄ j*|p.1|^((j:ℝ)*w-1) := by
  obtain ⟨R,hR,hRadius⟩ := p51e3H9_of_inputs n k Λ κ C_B hC_B
  obtain ⟨A,hA,hInverse⟩ := p51e3Fdb_reciprocal k C_B hC_B
  let E := (2:ℝ)^(2*k)*C_B*A
  let B := 1+C_B+E*(R+1)
  have hCBp : 0 < C_B := by linarith
  have hE : 0 < E := by dsimp [E]; positivity
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have hBp : 0 < B := by linarith
  have hCB : C_B ≤ B := by dsimp [B]; nlinarith
  have hEB : E*(R+1) ≤ B := by dsimp [B]; linarith
  refine ⟨fun j => B^(j+1),fun j => pow_pos hBp _,?_⟩
  intro uIn V₀ huIn hV₀ hcut Ω2 r φ hs
  dsimp only
  intro hBase
  let I := Ico uIn 0
  let J := Icc 0 V₀
  let D := P51x289.exterior uIn V₀
  let w := Elem.b0c n^2+1
  have hIn : I.Nontrivial := by
    refine ⟨uIn,⟨le_rfl,huIn⟩,uIn/2,⟨by linarith,by linarith⟩,?_⟩
    linarith
  have hJn : J.Nontrivial := ⟨0,⟨le_rfl,hV₀.le⟩,V₀,⟨hV₀.le,le_rfl⟩,hV₀.ne⟩
  have hIU := Calc.uniqueDiffOn_of_ordConnected ordConnected_Ico hIn
  have hJU := Calc.uniqueDiffOn_of_ordConnected ordConnected_Icc hJn
  have hconv : Convex ℝ D := (ordConnected_Ico : I.OrdConnected).convex.prod
    (ordConnected_Icc : J.OrdConnected).convex
  have hint : (interior D).Nonempty := by
    rw [show D = I ×ˢ J by rfl,interior_prod_eq]
    exact (Calc.interior_nonempty_of_ordConnected ordConnected_Ico hIn).prod
      (Calc.interior_nonempty_of_ordConnected ordConnected_Icc hJn)
  have hcl : D ⊆ closure (interior D) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure
  have hcollar := P51x289.p51e3Rpos_of_inputs n k κ C_B uIn V₀ hC_B hcut Ω2 r φ hBase
  have hrpos : ∀ p ∈ D, 0 < r p := by
    intro p hp
    exact lt_of_lt_of_le (div_pos (abs_pos.mpr hp.1.2.ne) (by norm_num)) (hcollar p hp).1
  have h9 := hRadius uIn V₀ huIn hV₀ hcut Ω2 r φ hs hBase
  have hinv : ∀ a ≤ k, ∀ p ∈ D,
      |((partialV D)^[a] (fun q => (r q)⁻¹)) p| ≤ A*|p.1|^((a:ℝ)*w-1) := by
    intro a ha p hp
    exact hInverse I J ordConnected_Ico ordConnected_Icc hIn hJn Λ w Ω2 r φ hs hrpos
      (fun q hq => (hcollar q hq).1)
      (fun j hj q hq => (hBase q hq).2.2.2.2.2.2.1 j (by omega)) a ha p hp hp.1.2.ne
  intro p hp j hj hjk
  refine ⟨((P51x289.p51e3Mix ordConnected_Ico ordConnected_Icc hIn hJn hs hrpos).1 j hj hjk p hp).1,?_⟩
  have hx : 0 < |p.1| := abs_pos.mpr hp.1.2.ne
  have hpow (a : ℕ) : (|p.1|^w)^a = |p.1|^((a:ℝ)*w) := by
    rw [← Real.rpow_mul_natCast hx.le]; congr 1; ring
  have hscale (a : ℕ) : |p.1|^((a:ℝ)*w-1) = |p.1|^((a:ℝ)*w)/|p.1| := by
    rw [show (a:ℝ)*w-1 = (a:ℝ)*w+(-1:ℝ) by ring,Real.rpow_add hx,Real.rpow_neg_one]
    ring
  have hr := hs.2.2.2.1
  have hφ := hs.2.2.2.2.1
  have htrace : ∀ V ∈ J, (p.1,V) ∈ D := fun V hV => ⟨hp.1,hV⟩
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hj1 : j-1+1 = j := Nat.sub_add_cancel hj
    have hn : j-1 ≤ k-1 := by omega
    let a := fun V => partialU D r (p.1,V)
    let b := fun V => partialV D φ (p.1,V)
    let c := fun V => partialV D r (p.1,V)
    let d := fun V => partialU D φ (p.1,V)
    let e := fun V => (r (p.1,V))⁻¹
    have hdr : ContDiffOn ℝ (j-1:ℕ) (partialU D r) D :=
      Calc.contDiffOn_partialU hs.2.1 (hr.of_le (by norm_cast; omega))
    have hvr : ContDiffOn ℝ (j-1:ℕ) (partialV D r) D :=
      Calc.contDiffOn_partialV hs.2.1 (hr.of_le (by norm_cast; omega))
    have hdφ : ContDiffOn ℝ (j-1:ℕ) (partialU D φ) D :=
      Calc.contDiffOn_partialU hs.2.1 (hφ.of_le (by norm_cast; omega))
    have hvφ : ContDiffOn ℝ (j-1:ℕ) (partialV D φ) D :=
      Calc.contDiffOn_partialV hs.2.1 (hφ.of_le (by norm_cast; omega))
    have ha : ContDiffOn ℝ (j-1:ℕ) a J :=
      hdr.comp
        (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hb : ContDiffOn ℝ (j-1:ℕ) b J :=
      hvφ.comp
        (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hc : ContDiffOn ℝ (j-1:ℕ) c J :=
      hvr.comp
        (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hd : ContDiffOn ℝ (j-1:ℕ) d J :=
      hdφ.comp
        (contDiffOn_const.prodMk contDiffOn_id) htrace
    have he : ContDiffOn ℝ (j-1:ℕ) e J :=
      ((hr.inv (fun q hq => (hrpos q hq).ne')).of_le (by norm_cast; omega)).comp
        (contDiffOn_const.prodMk contDiffOn_id) htrace
    have hab : ∀ l ≤ j-1, |iteratedDerivWithin l a J p.2| ≤ R*(|p.1|^w)^l := by
      intro l hl
      have hv := vertical_partialU_eq_mixed (by omega : l+1 ≤ k+1) hIU hJU hs.2.1 hcl hr hp
      change iteratedDerivWithin l a J p.2 = Cm232.mixedV I D l r p at hv
      rw [hv,hpow]
      exact (h9 p hp l (by omega)).2
    have hbb : ∀ l ≤ j-1, |iteratedDerivWithin l b J p.2| ≤ C_B*(|p.1|^w)*(|p.1|^w)^l := by
      intro l hl
      rw [← Bt233.iterate_partialV_trace (f := partialV D φ) hJU hs.2.1 htrace l
        (hvφ.of_le (by exact_mod_cast hl)) p.2 hp.2,
        ← Function.iterate_succ_apply]
      have hh := (hBase p hp).2.2.1 (l+1) (by omega) (by omega)
      convert hh using 1
      rw [← hpow (l+1),pow_succ]
      ring
    have hcb : ∀ l ≤ j-1, |iteratedDerivWithin l c J p.2| ≤ C_B*|p.1| *(|p.1|^w)*(|p.1|^w)^l := by
      intro l hl
      rw [← Bt233.iterate_partialV_trace (f := partialV D r) hJU hs.2.1 htrace l
        (hvr.of_le (by exact_mod_cast hl)) p.2 hp.2,
        ← Function.iterate_succ_apply]
      have hh := (hBase p hp).2.2.2.2.2.2.1 (l+1) (by omega)
      apply hh.trans_eq
      change C_B*|p.1|^((l+1:ℕ)*w+1) = C_B*|p.1| *(|p.1|^w)*(|p.1|^w)^l
      rw [Real.rpow_add hx ((l+1:ℕ)*w) 1,Real.rpow_one,← hpow (l+1),pow_succ]
      ring
    have hdb : ∀ l ≤ j-1, |iteratedDerivWithin l d J p.2| ≤ (B^j/|p.1|)*(|p.1|^w)^l := by
      intro l hl
      have hv := vertical_partialU_eq_mixed (by omega : l+1 ≤ k) hIU hJU hs.2.1 hcl hφ hp
      change iteratedDerivWithin l d J p.2 = Cm232.mixedV I D l φ p at hv
      rw [hv,hpow]
      by_cases hl0 : l = 0
      · subst l
        have hm0 := Cm232.mixedV_eq_partialU hIU hs.2.1
          (hφ.of_le (by exact_mod_cast (show 0+1 ≤ k by omega))) hp (n := 0)
        change Cm232.mixedV I D 0 φ p = partialU D φ p at hm0
        rw [hm0]
        have hBj : C_B ≤ B^j := hCB.trans (by simpa using pow_le_pow_right₀ hB hj)
        simpa only [Nat.cast_zero,zero_mul,Real.rpow_zero,mul_one,div_eq_mul_inv] using
          (hBase p hp).2.1.2.trans (mul_le_mul_of_nonneg_right hBj (by positivity))
      · have hprev := ih l (by omega) (by omega) (by omega)
        have hpower : B^(l+1) ≤ B^j := pow_le_pow_right₀ hB (by omega)
        calc
          _ ≤ B^(l+1)*|p.1|^((l:ℝ)*w-1) := hprev
          _ ≤ B^j*|p.1|^((l:ℝ)*w-1) := by gcongr
          _ = _ := by rw [hscale]; ring
    have heb : ∀ l ≤ j-1, |iteratedDerivWithin l e J p.2| ≤ (A/|p.1|)*(|p.1|^w)^l := by
      intro l hl
      rw [← Bt233.iterate_partialV_trace (f := fun q => (r q)⁻¹) hJU hs.2.1 htrace l
        ((hr.inv (fun q hq => (hrpos q hq).ne')).of_le (by norm_cast; omega)) p.2 hp.2,hpow]
      calc
        _ ≤ A*|p.1|^((l:ℝ)*w-1) := hinv l (by omega) p hp
        _ = _ := by rw [hscale]; ring
    have hsource := wave_source_jet_bound (by omega : j-1 ≤ k) hJU hp.2 ha hb hc hd he
      hCBp.le hA.le hR.le (by positivity : 0 ≤ B^j) hx (by positivity : 0 ≤ |p.1|^w)
      hab hbb hcb hdb heb
    have hm := Cm232.scalar_mixed ordConnected_Ico ordConnected_Icc hIn hJn hs hrpos
      (i := j-1) (by omega) hp
    rw [hj1] at hm
    change Cm232.mixedV I D j φ p = ((partialV D)^[j-1] (Ode4.bn08PhiSource D r φ)) p at hm
    change |Cm232.mixedV I D j φ p| ≤ B^(j+1)*|p.1|^((j:ℝ)*w-1)
    rw [hm,Bt233.iterate_partialV_trace hJU hs.2.1 htrace (j-1)
      ((Bnc04b.auxiliarySources hs hrpos).1.of_le (by exact_mod_cast hn)) p.2 hp.2]
    have hident : (fun V => Ode4.bn08PhiSource D r φ (p.1,V)) =
        (fun V => (-1/2:ℝ)*((a*b+c*d)*e) V) := by
      funext V
      dsimp [Ode4.bn08PhiSource,a,b,c,d,e]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [hident]
    have hBj : 1 ≤ B^j := one_le_pow₀ hB
    have hcoeff : E*(R+B^j) ≤ B^(j+1) := by
      calc
        _ ≤ E*((R+1)*B^j) := by
          apply mul_le_mul_of_nonneg_left _ hE.le
          nlinarith
        _ = (E*(R+1))*B^j := by ring
        _ ≤ B*B^j := by gcongr
        _ = B^(j+1) := by rw [pow_succ]; ring
    calc
      _ ≤ (E*(R+B^j)/|p.1|)*(|p.1|^w)^j := by simpa only [hj1] using hsource
      _ = (E*(R+B^j))*|p.1|^((j:ℝ)*w-1) := by rw [hpow,hscale]; ring
      _ ≤ _ := by gcongr

end CriticalCollapse.ExtOwnerC
