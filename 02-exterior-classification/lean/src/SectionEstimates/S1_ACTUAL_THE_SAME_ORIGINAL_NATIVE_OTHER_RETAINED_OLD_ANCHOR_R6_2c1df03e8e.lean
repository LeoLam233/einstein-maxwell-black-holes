import TOD4_TOD5_S1_ACTUAL_TWO_STRUCTURED_LOCAL_WEAK_ROOMS_GLUE_IN_THE_REAL_OPEN_BASE_SPAN_AT_THE_SAME_ORIGINAL_ANCHOR_R2
import TOD4_TOD5_S1_ACTUAL_EVERY_OVERLAPPING_REAL_WEAK_CHART_RETURNS_THE_SAME_OLD_ANCHOR_AT_ITS_OWN_CLOCK_FROM_THE_ACTUAL_SHORT_CLASS_R2

namespace EMClassification
open Set Filter Function Topology Metric Tod4
open scoped Topology Manifold ContDiff
noncomputable section
variable {M S X : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [TopologicalSpace X]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 4400000 in
/-- A real native weak height and the corresponding short section
form one structured weak room of the original quotient. This room
can receive *any* other retained old label with class and clock
in its actual working window, not only the centre for which the
box was initially chosen. -/
theorem ClassificationInput.actualS1_structured_weak_room_retains_the_exact_written_product_endpoints_and_true_closed_heights
    (H : ClassificationInput (M:=M) (S:=S)) (x : H.cutInExterior) (sides : ActualS1RetainedOriginalSides H x.val)
    (π : X→M) (U E : Set X) (Uo : IsOpen U) (φ : ℝ×X→X) (r : ℝ) (T : ActualS1ShortLocalFlowData U φ r)
    (τ : X→ℝ) (clk : ∀ x∈U,∀ t∈Icc (-r) r,τ (φ (t,x))=τ x+t)
    (F : OpenPartialHomeomorph (ℝ×SpaceModel) X)
    (Fclk : ∀ q∈F.source,τ (F q)=q.1) (p₀ : SpaceModel) (a : ℝ)
    (R : ActualS1ExactVisibleNativeRectangle ((fun q : SpaceModel×ℝ=>F (q.2,q.1)) ⁻¹' E)
      {q | (q.2,q.1)∈F.source∧q.2∈Ioo (a-r) (a+r)∧F (q.2,q.1)∈U} p₀ a)
    (move : ∀ y∈ball p₀ R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),φ (t-a,F (a,y))=F (t,y))
    (comp : ∀ y∈ball p₀ R.r,∀ t∈Ioo (a-R.ρ) (a+R.ρ),∀ s∈Ioo (a-R.ρ) (a+R.ρ),t<s →
      Chronological H.g H.timeDirection (π (F (t,y))) (π (F (s,y)))) :
    let A := actualS1ShortLocalFlowSetoid U φ r T
    let p : U→Quotient A := Quotient.mk A
    let D := p '' (Subtype.val ⁻¹' E)
    let P := π ⁻¹' ((Subtype.val : H.outside→M) '' sides.past)
    let M' := π ⁻¹' ((Subtype.val : H.outside→M) '' sides.future)
    let C : Set SpaceModel := {y | y∈ball p₀ R.r∧R.lo y≤R.hi y}
    Continuous p →
    ∀ (h : C→ℝ),Continuous h→(∀ y : C,h y∈Icc (R.lo y.val) (R.hi y.val))→
    (∀ y : C,∀ t∈Ioo (R.lo y.val) (R.hi y.val),∃ b : H.outside,b.val=π (F (t,y.val))∧
      (t<h y→b∈sides.past)∧(h y<t→b∈sides.future)) →
    ∀ (Z : Set SpaceModel) (e : OpenPartialHomeomorph (Quotient A) SpaceModel)
      (β : Z→Quotient A) (γ : Quotient A→U),
      Z⊆ball p₀ R.r→Z⊆e.target→IsOpenEmbedding β→
      (∀ y : Z,β y=e.symm y.val)→
      (∀ y : Z,∃ B : F (a,y.val)∈U,p ⟨F (a,y.val),B⟩=β y)→
      (∀ y : Z,(β y∈D↔R.lo y.val<R.hi y.val)∧(β y∈closure D↔R.lo y.val≤R.hi y.val))→
      ContinuousOn γ (closure D∩range β)→
      (∀ q∈closure D∩range β,p (γ q)=q)→
      (∀ y : Z,∀ Y : y.val∈C,(γ (β y)).val=F (h ⟨y.val,Y⟩,y.val))→
      (∀ y : Z,∀ Y : y.val∈C,h ⟨y.val,Y⟩∈Ioo (a-R.ρ) (a+R.ρ))→
      ∃ W : ActualS1ShortClosedWeakRoom U φ r T τ id D P M' E,
        W.O=range β∧W.J=Ioo (a-R.ρ) (a+R.ρ)∧W.γ=γ∧
        (∀ t y,W.f t y=F (t,e y))∧(∀ y,W.lo y=R.lo (e y)∧W.hi y=R.hi (e y))∧
        (∀ y∈W.O,e y∈Z∧(y∈D↔R.lo (e y)<R.hi (e y))∧
          (y∈closure D↔R.lo (e y)≤R.hi (e y)))∧
        (∀ y∈closure D∩W.O,∃ Y : e y∈C,W.h y=h ⟨e y,Y⟩∧W.h y∈W.J)∧
        ∀ (u : U) (k : OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)),
          u.val∈closure E→π u.val=k.point→k∈closure (H.otherEndActualSeparatedOriginalCut x.val)→
          p u∈W.O→τ u.val∈W.J→W.h (p u)=τ u.val := by
  classical
  intro A p D P M' C pc h hC hh signs Z e β γ ZR ZE βE eβ represent visible γC γp γh γJ
  let O := range β
  let J := Ioo (a-R.ρ) (a+R.ρ)
  let f (t : ℝ) (y : Quotient A) := F (t,e y)
  let s (y : Quotient A) := if Y : e y∈C then h ⟨e y,Y⟩ else a
  have ez (z : Z) : e (β z)=z.val := by rw [eβ]; exact e.right_inv (ZE z.property)
  have eSo : O⊆e.source := by
    rintro _ ⟨z,rfl⟩
    rw [eβ]
    exact e.map_target (ZE z.property)
  have cVis (y : Quotient A) (Y : y∈closure D∩O) : e y∈C := by
    obtain ⟨z,E⟩ := Y.2
    rw [←E,ez]
    exact ⟨ZR z.property,(visible z).2.mp (E.symm ▸ Y.1)⟩
  have sc : ContinuousOn s (closure D∩O) := by
    let Z' := closure D∩O
    let j (y : Z') : C := ⟨e y.val,cVis y.val y.property⟩
    have jc : Continuous j :=
      (continuousOn_iff_continuous_domRestrict.mp (e.continuousOn.mono
        (fun _ Y=>eSo Y.2))).subtype_mk _
    have H : Continuous (h∘j) := hC.comp jc
    have same : s∘(Subtype.val : Z'→Quotient A)=h∘j := by
      funext z
      change s z.val=h (j z)
      exact dite_eq_left (cVis z.val z.property)
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (s∘(Subtype.val : Z'→Quotient A))
    rw [same]
    exact H
  let g (z : Quotient A) := R.lo (e z)
  let h' (z : Quotient A) := R.hi (e z)
  let room : ActualS1ShortClosedWeakRoom U φ r T τ id D P M' E := by
    refine ⟨O,βE.isOpen_range,J,isOpen_Ioo,a,f,g,h',s,sc,γ,γC,?_ ,?_ ,?_ ,?_⟩
    · intro y Y
      obtain ⟨z,rfl⟩ := Y
      obtain ⟨B,claim⟩ := represent z
      change ∃ B : F (a,e (β z))∈U,p ⟨F (a,e (β z)),B⟩=β z
      rw [ez]
      exact ⟨B,claim⟩
    · intro y Y t Tt
      obtain ⟨z,rfl⟩ := Y
      have X : (t,z.val)∈F.source∧t∈Ioo (a-r) (a+r)∧F (t,z.val)∈U :=
        R.buffer (show (z.val,t)∈ball p₀ R.r×ˢJ from ⟨ZR z.property,Tt⟩)
      change F (t,e (β z))∈U∧τ (F (t,e (β z)))=t∧t-a∈Icc (-r) r∧
        φ (t-a,F (a,e (β z)))=F (t,e (β z))
      rw [ez]
      exact ⟨X.2.2,Fclk _ X.1,⟨by linarith only [X.2.1.1],by linarith only [X.2.1.2]⟩,
        move z.val (ZR z.property) t Tt⟩
    · intro y Y
      obtain ⟨z,Z⟩ := Y.2
      have pos : R.lo z.val<R.hi z.val := (visible z).1.mp (Z.symm ▸ Y.1)
      let v : C := ⟨z.val,ZR z.property,pos.le⟩
      have eY : e y=z.val := Z ▸ ez z
      have wY : s y=h v := by
        dsimp only [s]
        rw [dite_eq_left (by rw [eY]; exact v.property)]
        exact congrArg h (Subtype.ext eY)
      change R.lo (e y)<R.hi (e y)∧
        (∀ t∈J,t∈Ioo (R.lo (e y)) (R.hi (e y))↔F (t,e y)∈E)∧
        s y∈Icc (R.lo (e y)) (R.hi (e y))∧
        (∀ t∈Ioo (R.lo (e y)) (R.hi (e y)),t<s y→F (t,e y)∈P)∧
        (∀ t∈Ioo (R.lo (e y)) (R.hi (e y)),s y<t→F (t,e y)∈M')
      rw [eY,wY]
      refine ⟨pos,(fun t T=>(R.exact_side z.val (ZR z.property) t T).symm),hh v,?_ ,?_⟩
      · intro t T w
        obtain ⟨b,V,PB,_⟩ := signs v t T
        exact ⟨b,PB w,V⟩
      · intro t T w
        obtain ⟨b,V,_,FB⟩ := signs v t T
        exact ⟨b,FB w,V⟩
    · intro y Y
      refine ⟨?_,γp y Y⟩
      obtain ⟨z,rfl⟩ := Y.2
      have E : e (β z)∈C := cVis (β z) Y
      have Hh : s (β z)=h ⟨z.val,ez z ▸ E⟩ := by
        dsimp only [s]
        rw [dite_eq_left E]
        exact congrArg h (Subtype.ext (ez z))
      rw [γh z (ez z ▸ E)]
      change F (h ⟨z.val,ez z ▸ E⟩,z.val)=F (s (β z),e (β z))
      calc
        F (h ⟨z.val,ez z ▸ E⟩,z.val) = F (s (β z),z.val) :=
          congrArg (fun t : ℝ=>F (t,z.val)) Hh.symm
        _ = F (s (β z),e (β z)) :=
          congrArg (fun y : SpaceModel=>F (s (β z),y)) (ez z).symm
  have view (y : Quotient A) (Y : y∈O) : e y∈Z∧(y∈D↔R.lo (e y)<R.hi (e y))∧
      (y∈closure D↔R.lo (e y)≤R.hi (e y)) := by
    obtain ⟨z,rfl⟩ := Y
    rw [ez z]
    exact ⟨z.property,visible z⟩
  have closedRead (y : Quotient A) (Y : y∈closure D∩O) :
      ∃ W : e y∈C,s y=h ⟨e y,W⟩∧s y∈J := by
    have W := cVis y Y
    obtain ⟨z,rfl⟩ := Y.2
    refine ⟨W,dite_eq_left W,?_⟩
    rw [show s (β z)=h ⟨e (β z),W⟩ from dite_eq_left W]
    have Z' := γJ z (ez z ▸ W)
    exact (congrArg h (Subtype.ext (ez z).symm : (⟨z.val,ez z ▸ W⟩ : C)=⟨e (β z),W⟩)) ▸ Z'
  refine ⟨room,rfl,rfl,rfl,fun _ _=>rfl,fun _=>⟨rfl,rfl⟩,view,closedRead,?_⟩
  intro u k uE uP kO UO TJ
  obtain ⟨z,Z⟩ := UO
  have uA : u∈closure ((Subtype.val : U→X) ⁻¹' E) :=
    (actualS1_open_true_transverse_chart_reads_the_actual_relative_visible_closure
      (Subtype.val : U→X) Uo.isOpenEmbedding_subtypeVal E u).mp uE
  have pC : p u∈closure D := by
    apply mem_closure_iff_nhds.mpr
    intro O ON
    obtain ⟨v,V,V'⟩ := mem_closure_iff_nhds.mp uA _
      ((show Tendsto p (𝓝 u) (𝓝 (p u)) from pc.continuousAt).eventually ON)
    exact ⟨p v,V,⟨v,V',rfl⟩⟩
  have sZ : β z∈closure D := Z.symm ▸ pC
  have cz : z.val∈C := ⟨ZR z.property,(visible z).2.mp sZ⟩
  let y : C := ⟨z.val,cz⟩
  obtain ⟨B,Bβ⟩ := represent z
  have S := H.actualS1_every_receiving_short_weak_chart_pins_the_common_original_old_anchor_in_height_and_in_the_true_source
    x sides k kO π U E φ r T τ clk F Fclk p₀ a R u uE uP z.val (ZR z.property) (h y)
    (hh y) TJ B (move z.val (ZR z.property)) (comp z.val (ZR z.property)) (signs y)
    (Z.symm.trans Bβ.symm)
  change s (p u)=τ u.val
  rw [←Z]
  dsimp only [s]
  have E : e (β z)∈C := (ez z).symm ▸ cz
  rw [dite_eq_left E]
  exact (congrArg h (Subtype.ext (ez z))).trans S.1

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualS1_structured_weak_room_retains_the_exact_written_product_endpoints_and_true_closed_heights
