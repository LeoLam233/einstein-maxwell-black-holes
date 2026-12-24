import integration_tod3.SpinActualTruePrimitiveBuildsTheSameGlobalSmoothSpinLiftAndOriginalVolume

/-! A lifted transition on one common original polar room is the
identity. On such triple intersections the genuine spin obstruction
vanishes even if the removed center is used in the topology of the
filled star. On all other intersections use actual preconnectedness,
not a metric extended across a new point. -/
namespace EMClassification.Tod3.SpinObstruction
open Set Function Filter SpinClifford Tod4 PairedGeometry MeasureTheory
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7400000

variable {M J I : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_spin_the_original_capped_nerve_defect_is_constant_in_each_true_intersection_without_any_metric_on_the_new_centers
    (F : ActualC30RMarkedSpinPrelift A) (p : J → M) (room : J → Option I)
    (diff : ∀ a b, ContDiffOn ℝ ∞ (A.transition a b) (A.spinOverlap a b))
    (same : ∀ a b i, room a = some i → room b = some i →
      ∀ x, F.lift (p a) (p b) x = actualSpinQOne)
    (split : ∀ a b c,
      IsPreconnected ((A.chart (p a)).source ∩ ((A.chart (p b)).source ∩ (A.chart (p c)).source)) ∨
        ∃ i, room a = some i ∧ room b = some i ∧ room c = some i) :
    ∀ a b c x y, x ∈ (A.chart (p a)).source → x ∈ (A.chart (p b)).source → x ∈ (A.chart (p c)).source →
      y ∈ (A.chart (p a)).source → y ∈ (A.chart (p b)).source → y ∈ (A.chart (p c)).source →
      F.defect (p a) (p b) (p c) x = F.defect (p a) (p b) (p c) y := by
  intro a b c x y xA xB xC yA yB yC
  rcases split a b c with C | ⟨i,h₁,h₂,h₃⟩
  · exact actual_spin_real_triple_defect_constant_between_physical_points F diff (p a) (p b) (p c) _
      C (fun _ hh => hh) x y ⟨xA,xB,xC⟩ ⟨yA,yB,yC⟩
  · have van (z : M) : F.defect (p a) (p b) (p c) z=0 := by
      rw [ActualC30RMarkedSpinPrelift.defect,same b c i h₂ h₃ z,same a b i h₁ h₂ z,same a c i h₁ h₃ z,
        (actual_native_spin_quaternion_unit_identity actualSpinQOne).1]
      simp [actualNativeRelativeSpinSign,actualNativeQuaternionPair,actualSpinQOne,dot]
    rw [van x,van y]

variable {F₀ E T : Type*} [Fintype F₀] [DecidableEq F₀] [DecidableEq E] [Fintype T] [DecidableEq T]
  [LinearOrder J]

theorem actual_spin_the_physical_prelift_defect_on_the_filled_nerve_is_a_true_cocycle_and_uses_the_closed_cell_correction_on_the_original_metric
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [SecondCountableTopology M]
    (F : ActualC30RMarkedSpinPrelift A) (p : J → M) (sel : M → J)
    (cover : ∀ x, x ∈ (A.chart (p (sel x))).source)
    (constant : ∀ a b c x y, x ∈ (A.chart (p a)).source → x ∈ (A.chart (p b)).source →
      x ∈ (A.chart (p c)).source → y ∈ (A.chart (p a)).source → y ∈ (A.chart (p b)).source →
      y ∈ (A.chart (p c)).source → F.defect (p a) (p b) (p c) x = F.defect (p a) (p b) (p c) y)
    (tri : F₀ → Fin 3 → J) (vertex : T → Fin 4 → J)
    (fac : T → Fin 4 → F₀) (point : F₀ → M) (middle : T → M) (ed : J → J → E)
    (pts : ∀ f i, point f ∈ (A.chart (p (tri f i))).source)
    (mids : ∀ t i, middle t ∈ (A.chart (p (vertex t i))).source)
    (ordered : ∀ t j, tri (fac t j) = actualSpinTetrahedronFaceVertices (vertex t) j)
    (d₃ : (T → ZMod 2) →ₗ[ZMod 2] (F₀ → ZMod 2))
    (d₂ : (F₀ → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2))
    (inc : ∀ t, d₃ (Pi.single t 1) = ∑ i : Fin 4, Pi.single (fac t i) 1)
    (registration : ∀ a b c x, a < b → b < c →
      x ∈ (A.chart (p a)).source → x ∈ (A.chart (p b)).source → x ∈ (A.chart (p c)).source →
      ∃ f : F₀, tri f = ![a,b,c] ∧
        d₂ (Pi.single f 1) = Pi.single (ed a b) 1 + Pi.single (ed b c) 1 + Pi.single (ed a c) 1)
    (correction : ∀ φ : (F₀ → ZMod 2) →ₗ[ZMod 2] ZMod 2, (∀ z, φ (d₃ z)=0) →
      ∃ β : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2, β.comp d₂=φ) :
    let B := A.actualSelectPhysicalCover p sel cover
    ∃ (G : ActualC30RMarkedSpinLift B) (b : J → J → ZMod 2), B.volume = A.volume ∧
      (∀ x, G.coframe x = F.coframe (p (sel x))) ∧
      ∀ x y v, G.lift x y v = actualSpinLiftSign (b (sel x) (sel y)) (F.lift (p (sel x)) (p (sel y)) v) := by
  classical
  intro B
  let c := fun f => F.defect (p (tri f 0)) (p (tri f 1)) (p (tri f 2)) (point f)
  have atMiddle (t : T) (j : Fin 4) (i : Fin 3) :
      middle t ∈ (A.chart (p (tri (fac t j) i))).source := by
    fin_cases j <;> fin_cases i <;> rw [ordered] <;> exact mids t _
  have cellWise (t : T) : actualSpinFaceChargeLinear c (d₃ (Pi.single t 1))=0 := by
    let a := fun i => p (vertex t i)
    let x := middle t
    have C (j : Fin 4) :
        c (fac t j) = F.defect (p (tri (fac t j) 0)) (p (tri (fac t j) 1)) (p (tri (fac t j) 2)) x :=
      constant (tri (fac t j) 0) (tri (fac t j) 1) (tri (fac t j) 2) (point (fac t j)) x
        (pts (fac t j) 0) (pts (fac t j) 1) (pts (fac t j) 2)
        (atMiddle t j 0) (atMiddle t j 1) (atMiddle t j 2)
    have H := F.defect_true_marked_cocycle (mids t 0) (mids t 1) (mids t 2) (mids t 3)
    let y₀ := F.defect (a 1) (a 2) (a 3) x
    let y₁ := F.defect (a 0) (a 2) (a 3) x
    let y₂ := F.defect (a 0) (a 1) (a 3) x
    let y₃ := F.defect (a 0) (a 1) (a 2) x
    change y₃+y₁=y₀+y₂ at H
    rw [inc,map_sum]
    simp only [actual_spin_real_face_charge_on_one_oriented_triangle,C,Fin.sum_univ_four,ordered]
    change y₀+y₁+y₂+y₃=0
    rw [show y₀+y₁+y₂+y₃=(y₀+y₂)+(y₃+y₁) by abel,H,ActualDualWalk.zmod_two_add_self]
  have vanish (z : T → ZMod 2) : actualSpinFaceChargeLinear c (d₃ z)=0 := by
    have e : (∑ t, z t • Pi.single t (1:ZMod 2))=z := by
      funext t
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      simp [mul_ite]
    calc
      _ = actualSpinFaceChargeLinear c (d₃ (∑ t, z t • Pi.single t 1)) :=
        congrArg (fun w => actualSpinFaceChargeLinear c (d₃ w)) e.symm
      _ = 0 := by simp only [map_sum,map_smul,cellWise,smul_zero,Finset.sum_const_zero]
  obtain ⟨β,pr⟩ := correction (actualSpinFaceChargeLinear c) vanish
  let s := fun a b => β (Pi.single (ed a b) 1)
  have incRows (a b d : J) (x : M) (ab : a < b) (bd : b < d)
      (ha : x ∈ (A.chart (p a)).source) (hb : x ∈ (A.chart (p b)).source)
      (hd : x ∈ (A.chart (p d)).source) :
      F.defect (p a) (p b) (p d) x = s b d+s a b+s a d := by
    obtain ⟨f,hf,row⟩ := registration a b d x ab bd ha hb hd
    have pa : point f ∈ (A.chart (p a)).source := by simpa [hf] using pts f 0
    have pb : point f ∈ (A.chart (p b)).source := by simpa [hf] using pts f 1
    have pd : point f ∈ (A.chart (p d)).source := by simpa [hf] using pts f 2
    have r : β (d₂ (Pi.single f 1)) = c f :=
      (congrArg (fun w : (F₀ → ZMod 2) →ₗ[ZMod 2] ZMod 2 => w (Pi.single f 1)) pr).trans
        (actual_spin_real_face_charge_on_one_oriented_triangle c f)
    have dval : c f = F.defect (p a) (p b) (p d) (point f) := by
      dsimp only [c]
      rw [hf]
      rfl
    rw [constant a b d x (point f) ha hb hd pa pb pd,←dval,←r,row,map_add,map_add]
    exact congrArg (fun w : ZMod 2 => w + s a d) (add_comm (s a b) (s b d))
  let one := fun a => F.defect (p a) (p a) (p a) (p a)
  let U := fun a b => (A.chart (p a)).source ∩ (A.chart (p b)).source
  let back := fun a b => if h : (U a b).Nonempty then F.defect (p a) (p b) (p a) h.choose else 0
  have oneRead (a : J) (x : M) (ha : x ∈ (A.chart (p a)).source) :
      F.defect (p a) (p a) (p a) x = one a :=
    constant a a a x (p a) ha ha ha (A.memSource _) (A.memSource _) (A.memSource _)
  have backRead (a b : J) (x : M) (_ : a < b)
      (ha : x ∈ (A.chart (p a)).source) (hb : x ∈ (A.chart (p b)).source) :
      F.defect (p a) (p b) (p a) x = back a b := by
    have h : (U a b).Nonempty := ⟨x,ha,hb⟩
    simp only [back,dite_eq_left h]
    exact constant a b a x h.choose ha hb ha h.choose_spec.1 h.choose_spec.2 h.choose_spec.1
  let b := actualSpinCorrectingSignsInAllOrders s one back
  have prices :=
    actual_spin_original_face_primitive_and_physical_repeated_overlap_signs_correct_all_orders F p s one back
      oneRead backRead incRows
  obtain ⟨G,frame,lift⟩ :=
    actual_spin_corrected_physical_label_cover_gives_one_original_marked_spin_lift F p sel cover b prices
  exact ⟨G,b,A.actual_selected_label_cover_preserves_the_full_original_physical_volume p sel cover,frame,lift⟩

#print axioms actual_spin_the_original_capped_nerve_defect_is_constant_in_each_true_intersection_without_any_metric_on_the_new_centers
#print axioms actual_spin_the_physical_prelift_defect_on_the_filled_nerve_is_a_true_cocycle_and_uses_the_closed_cell_correction_on_the_original_metric
end
end EMClassification.Tod3.SpinObstruction