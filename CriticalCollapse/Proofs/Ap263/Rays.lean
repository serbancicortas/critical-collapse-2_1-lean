module

public import CriticalCollapse.Proofs.Geom2.Gronwall2DBPast

@[expose] public section
namespace CriticalCollapse.Ap263
open Set Geom Geom2

/-- Graph node GT-CONT-AP (L.220–222): the stopped
u-ray ends in the closure of the known set and stays outside it before stopping. -/
theorem stoppedRayU {S Z : Set (ℝ × ℝ)} {q : ℝ × ℝ} {e : ℝ}
    (hqe : q.1 ≤ e) (he : (e,q.2) ∈ Z)
    (hray : ∀ u, q.1 ≤ u → u ≤ e → (u,q.2) ∈ S) :
    q.1 ≤ uZ Z q ∧ uZ Z q ≤ e ∧
    (uZ Z q,q.2) ∈ S ∩ closure Z ∧
    (∀ u ∈ Icc q.1 (uZ Z q), (u,q.2) ∈ S) ∧
    (∀ u ∈ Ioo q.1 (uZ Z q), (u,q.2) ∉ Z) := by
  let A : Set ℝ := {u | q.1 ≤ u ∧ (u,q.2) ∈ Z}
  have hne : A.Nonempty := ⟨e,hqe,he⟩
  have hb : BddBelow A := ⟨q.1,fun _ h => h.1⟩
  have hlow : q.1 ≤ uZ Z q := le_csInf hne (fun _ h => h.1)
  have hhigh : uZ Z q ≤ e := csInf_le hb ⟨hqe,he⟩
  have hcl : (uZ Z q,q.2) ∈ closure Z := by
    exact map_mem_closure (f := fun u : ℝ => (u,q.2))
      (show Continuous (fun u : ℝ => (u,q.2)) by fun_prop)
      (csInf_mem_closure hne hb) (fun _ (h : _ ∈ A) => h.2)
  refine ⟨hlow,hhigh,⟨hray _ hlow hhigh,hcl⟩,
    fun u hu => hray u hu.1 (hu.2.trans hhigh),fun u hu hz => ?_⟩
  have hh : uZ Z q ≤ u := csInf_le hb ⟨hu.1.le,hz⟩
  exact hu.2.not_ge hh

/-- Graph node GT-CONT-AP (L.220–222): the stopped
xi-ray ends in the closure of the known set and stays outside it after stopping. -/
theorem stoppedRayV {S Z : Set (ℝ × ℝ)} {q : ℝ × ℝ} {e : ℝ}
    (heq : e ≤ q.2) (he : (q.1,e) ∈ Z)
    (hray : ∀ v, e ≤ v → v ≤ q.2 → (q.1,v) ∈ S) :
    e ≤ xiZ Z q ∧ xiZ Z q ≤ q.2 ∧
    (q.1,xiZ Z q) ∈ S ∩ closure Z ∧
    (∀ v ∈ Icc (xiZ Z q) q.2, (q.1,v) ∈ S) ∧
    (∀ v ∈ Ioo (xiZ Z q) q.2, (q.1,v) ∉ Z) := by
  let A : Set ℝ := {v | v ≤ q.2 ∧ (q.1,v) ∈ Z}
  have hne : A.Nonempty := ⟨e,heq,he⟩
  have hb : BddAbove A := ⟨q.2,fun _ h => h.1⟩
  have hlow : e ≤ xiZ Z q := le_csSup hb ⟨heq,he⟩
  have hhigh : xiZ Z q ≤ q.2 := csSup_le hne (fun _ h => h.1)
  have hcl : (q.1,xiZ Z q) ∈ closure Z := by
    exact map_mem_closure (show Continuous (fun v : ℝ => (q.1,v)) by fun_prop)
      (csSup_mem_closure hne hb) (fun _ h => h.2)
  refine ⟨hlow,hhigh,⟨hray _ hlow hhigh,hcl⟩,
    fun v hv => hray v (hlow.trans hv.1) hv.2,fun v hv hz => ?_⟩
  have hh : v ≤ xiZ Z q := le_csSup hb ⟨hv.2.le,hz⟩
  exact hv.1.not_ge hh

/-- Graph node GT-CONT-AP (371): both stopped rays in
the rectangle case reach S intersect closure Z and stay in S minus Z internally. -/
theorem stoppedRays_typeR {u₁ u₂ v₁ v₂ : ℝ} {S Z : Set (ℝ × ℝ)}
    (hS : IsBPast (kR u₁ u₂ v₁ v₂) S) (hZ : IsBPast (kR u₁ u₂ v₁ v₂) Z)
    (hZS : Z ⊆ S) (hDZ : dataR u₁ u₂ v₁ v₂ ∩ S ⊆ Z) {q : ℝ × ℝ} (hq : q ∈ S) :
    (q.1 ≤ uZ Z q ∧ uZ Z q ≤ u₂ ∧ (uZ Z q,q.2) ∈ S ∩ closure Z ∧
      (∀ u ∈ Icc q.1 (uZ Z q), (u,q.2) ∈ S) ∧
      (∀ u ∈ Ioo q.1 (uZ Z q), (u,q.2) ∉ Z)) ∧
    (v₁ ≤ xiZ Z q ∧ xiZ Z q ≤ q.2 ∧ (q.1,xiZ Z q) ∈ S ∩ closure Z ∧
      (∀ v ∈ Icc (xiZ Z q) q.2, (q.1,v) ∈ S) ∧
      (∀ v ∈ Ioo (xiZ Z q) q.2, (q.1,v) ∉ Z)) := by
  obtain ⟨ru,eu,-,rv,ev,-⟩ :=
    (gtContBp_typeR u₁ u₂ v₁ v₂).2.2.2.2.2 S Z hS hZ hZS hDZ q hq
  exact ⟨stoppedRayU (hS.1 hq).1.2 eu.2 ru, stoppedRayV (hS.1 hq).2.1 ev.2 rv⟩

/-- Graph node GT-CONT-AP (371): the same stopped-ray
facts in the mixed centre/cone geometry. -/
theorem stoppedRays_typeM {u₁ uS X₂ : ℝ} (hu : u₁ < uS) (hv : uS < X₂)
    {S Z : Set (ℝ × ℝ)} (hS : IsBPast (kM u₁ uS X₂) S)
    (hZ : IsBPast (kM u₁ uS X₂) Z) (hZS : Z ⊆ S)
    (hDZ : dataM u₁ uS X₂ ∩ S ⊆ Z) {q : ℝ × ℝ} (hq : q ∈ S) :
    (q.1 ≤ uZ Z q ∧ uZ Z q ≤ min uS q.2 ∧ (uZ Z q,q.2) ∈ S ∩ closure Z ∧
      (∀ u ∈ Icc q.1 (uZ Z q), (u,q.2) ∈ S) ∧
      (∀ u ∈ Ioo q.1 (uZ Z q), (u,q.2) ∉ Z)) ∧
    (q.1 ≤ xiZ Z q ∧ xiZ Z q ≤ q.2 ∧ (q.1,xiZ Z q) ∈ S ∩ closure Z ∧
      (∀ v ∈ Icc (xiZ Z q) q.2, (q.1,v) ∈ S) ∧
      (∀ v ∈ Ioo (xiZ Z q) q.2, (q.1,v) ∉ Z)) := by
  obtain ⟨ru,eu,-,rv,ev,-⟩ :=
    (gtContBp_typeM u₁ uS X₂ hu hv).2.2.2.2.2 S Z hS hZ hZS hDZ q hq
  have hk := hS.1 hq
  exact ⟨stoppedRayU (le_min hk.2.1 hk.2.2.1) eu.2 ru,
    stoppedRayV hk.2.2.1 ev.2 rv⟩

end CriticalCollapse.Ap263
