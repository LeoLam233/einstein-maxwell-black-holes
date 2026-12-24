import DOC_ACTUAL_FLOWBOX_ORBIT_PROJECTION_R2
import DOC_ACTUAL_ORIGINAL_ORBIT_TOPOLOGY_R2

/-! Descend a genuine whole-line corotating end collar to the
original stationary quotient. The time-angle shear uses the
positive physical time factor and the given angular action.
No finite local flowbox is promoted to a full end collar. -/
namespace EMClassification.Tod4
open Set Function TopologicalSpace Topology
open scoped Topology Manifold ContDiff
noncomputable section

variable {Y : Type*} [TopologicalSpace Y]

def actualStationaryWholeCollarShear
    (a : ℝ) (a0 : a≠0) (rot : ℝ→Y→Y)
    (zero : ∀ y,rot 0 y=y)
    (add : ∀ s t y,rot (s+t) y=rot s (rot t y))
    (C : Continuous (fun s : ℝ×Y=>rot s.1 s.2)) :
    (ℝ×Y) ≃ₜ (ℝ×Y) where
  toFun := fun z=>(a*z.1,rot (a*z.1) z.2)
  invFun := fun z=>(z.1/a,rot (-z.1) z.2)
  left_inv := by
    rintro ⟨t,y⟩
    apply Prod.ext
    · change a*t/a=t
      field_simp
    · change rot (-(a*t)) (rot (a*t) y)=y
      rw [←add,neg_add_cancel,zero]
  right_inv := by
    rintro ⟨t,y⟩
    have E : a*(t/a)=t := by field_simp
    apply Prod.ext
    · exact E
    · change rot (a*(t/a)) (rot (-t) y)=y
      rw [E,←add,add_neg_cancel,zero]
  continuous_toFun := by
    have h : Continuous (fun z : ℝ×Y=>a*z.1) := continuous_const.mul continuous_fst
    exact h.prodMk (C.comp (h.prodMk continuous_snd))
  continuous_invFun := by
    have h : Continuous (fun z : ℝ×Y=>z.1/a) := continuous_fst.div_const a
    exact h.prodMk (C.comp (continuous_fst.neg.prodMk continuous_snd))

theorem actualStationaryWholeCollarShear_exact_time_and_angle
    (a : ℝ) (a0 : a≠0) (rot : ℝ→Y→Y)
    (zero : ∀ y,rot 0 y=y) (add : ∀ s t y,rot (s+t) y=rot s (rot t y))
    (C : Continuous (fun s : ℝ×Y=>rot s.1 s.2)) (s t : ℝ) (y : Y) :
    actualStationaryWholeCollarShear a a0 rot zero add C (s+t,y)=
      (a*s+(actualStationaryWholeCollarShear a a0 rot zero add C (t,y)).1,
        rot (a*s) (actualStationaryWholeCollarShear a a0 rot zero add C (t,y)).2) := by
  change (a*(s+t),rot (a*(s+t)) y)=(a*s+a*t,rot (a*s) (rot (a*t) y))
  rw [mul_add,add]

variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actualStationary_same_whole_line_end_descends_openly_to_actual_B
    (H : ClassificationInput (M:=M) (S:=S)) (C : ℝ×Y→H.actualOutsideOpen)
    (CI : Function.Injective C) (CC : Continuous C) (CO : IsOpenMap C)
    (action : ∀ s t y,H.flow.eval s (C (t,y)).val=(C (s+t,y)).val) :
    IsOpenEmbedding (fun y=>H.actualOrbitProjection (C (0,y))) := by
  let f := fun y=>H.actualOrbitProjection (C (0,y))
  have qC : Continuous H.actualOrbitProjection :=
    H.actualOutsideOrbitOpenProjection.continuous
  have c : Continuous f := qC.comp (CC.comp (continuous_const.prodMk continuous_id))
  have i : Function.Injective f := by
    intro y z E
    have eq := Quotient.exact E
    obtain ⟨s,hs⟩ := eq
    have a : C (s,y)=C (0,z) := by
      apply Subtype.ext
      simpa only [add_zero] using (action s 0 y).symm.trans hs
    exact congrArg Prod.snd (CI a)
  have o : IsOpenMap f := by
    intro U Uo
    let V : Set (ℝ×Y) := (univ:Set ℝ)×ˢ U
    have Vo : IsOpen V := isOpen_univ.prod Uo
    have E : f '' U=H.actualOrbitProjection '' (C '' V) := by
      ext b
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨C (0,y),⟨(0,y),⟨mem_univ _,hy⟩,rfl⟩,rfl⟩
      · rintro ⟨x,⟨⟨t,y⟩,hy,rfl⟩,rfl⟩
        have E : H.actualOrbitProjection (C (0,y))=H.actualOrbitProjection (C (t,y)) :=
          Quotient.sound ⟨t,by simpa only [add_zero] using action t 0 y⟩
        exact ⟨y,hy.2,E⟩
    rw [E]
    exact H.actualOutsideOrbitOpenProjection.isOpenMap _ (CO _ Vo)
  exact Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨c,i,o⟩

theorem actualStationary_corotating_whole_line_end_descends_same_B
    (H : ClassificationInput (M:=M) (S:=S)) (C : ℝ×Y→H.actualOutsideOpen)
    (CI : Function.Injective C) (CC : Continuous C) (CO : IsOpenMap C)
    (a : ℝ) (a₀ : 0<a) (rot : ℝ→Y→Y)
    (zero : ∀ y,rot 0 y=y) (add : ∀ s t y,rot (s+t) y=rot s (rot t y))
    (rotC : Continuous (fun s : ℝ×Y=>rot s.1 s.2))
    (action : ∀ s t y,H.flow.eval s (C (t,y)).val=(C (a*s+t,rot (a*s) y)).val) :
    IsOpenEmbedding (fun y=>H.actualOrbitProjection (C (0,y))) := by
  let A := actualStationaryWholeCollarShear a a₀.ne' rot zero add rotC
  let E := C∘A
  have ac (s t : ℝ) (y : Y) : H.flow.eval s (E (t,y)).val=(E (s+t,y)).val := by
    rw [show E (t,y)=C (A (t,y)) from rfl]
    rw [show E (s+t,y)=C (A (s+t,y)) from rfl,
      actualStationaryWholeCollarShear_exact_time_and_angle]
    exact action s (A (t,y)).1 (A (t,y)).2
  have h := actualStationary_same_whole_line_end_descends_openly_to_actual_B H E
    (CI.comp A.injective) (CC.comp A.continuous) (CO.comp A.isOpenMap) ac
  have k (y : Y) : A (0,y)=(0,y) := by
    change (a*0,rot (a*0) y)=(0,y)
    rw [mul_zero,zero]
  have K : (fun y=>H.actualOrbitProjection (C (0,y)))=(fun y=>H.actualOrbitProjection (E (0,y))) :=
    funext (fun y=>by change H.actualOrbitProjection (C (0,y))=H.actualOrbitProjection (C (A (0,y))); rw [k])
  exact K.symm ▸ h

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualStationaryWholeCollarShear_exact_time_and_angle
#print axioms EMClassification.Tod4.actualStationary_same_whole_line_end_descends_openly_to_actual_B
#print axioms EMClassification.Tod4.actualStationary_corotating_whole_line_end_descends_same_B