import C30RSeatSpin.OriginalPhysicalTheSameMovingFixedAlphaFinalGraphSamplesItsOwnUniformOriginalSpacetimeFieldLimitsR2
import C30RSeatSpin.OriginalPhysicalTheSameFixedAlphaFinalGraphFirstJetsConvergeToTheirOwnZeroTimePhysicalColumnsR3
import TOD4_GRAPH_ACTUAL_TILTED_SAME_NATIVE_REPACK_R2

/-! The old physical launch angle and the final fixed angle are two
coordinates of the same extreme spacetime room, not two graph
solutions. The true continuous angular action supplies both smooth
directions on their natural open domains, preserving time and radius.
Its negative-time formula composes with the exact final graph germ. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Topology Tod4 RestHarmonic C30RSeatEnds StationaryRicci ChartCovariance
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false

local notation "X" => SpaceTimeModel
local notation "W" => SpaceModel
local notation "Y" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Y)
local notation "P" => (ℝ×(ℝ×Y))

variable {C : Type*} [TopologicalSpace C] [ChartedSpace Y C] [IsManifold PC ∞ C]

def actualFixedAlphaOriginalAngleMotion (i : C) (Φ : C×ℝ→C) (a : ℝ) (q : P) : C :=
  Φ ((chartAt Y i).symm q.2.2,a*(q.2.1*q.1))

def actualFixedAlphaOriginalPhaseWindow (i : C) (Φ : C×ℝ→C) (a : ℝ) : Set P :=
  {q | q.2.2∈(chartAt Y i).target ∧ actualFixedAlphaOriginalAngleMotion i Φ a q∈(chartAt Y i).source}

def actualFixedAlphaOriginalPhaseTurn (i : C) (Φ : C×ℝ→C) (a : ℝ) (q : P) : P :=
  (q.1,q.2.1,chartAt Y i (actualFixedAlphaOriginalAngleMotion i Φ a q))

def actualFixedAlphaOriginalNativeTurn (i : C) (Φ : C×ℝ→C) (a : ℝ) : X→X :=
  actualOriginalFixedAlphaPhaseEquiv ∘ actualFixedAlphaOriginalPhaseTurn i Φ a ∘
    actualOriginalFixedAlphaPhaseEquiv.symm

theorem the_original_fixed_alpha_room_has_two_actual_smooth_directions_which_move_only_its_own_physical_angle
    (i : C) (Φ : C×ℝ→C) (a : ℝ)
    (smooth : ContMDiff (ModelWithCorners.prod PC RModel) PC ∞ Φ)
    (zero : ∀y,Φ (y,0)=y)
    (grp : ∀y s t,Φ (y,s+t)=Φ (Φ (y,s),t)) :
    let O := actualOriginalFixedAlphaPhaseEquiv.symm ⁻¹' actualFixedAlphaOriginalPhaseWindow i Φ a
    let V := actualOriginalFixedAlphaPhaseEquiv.symm ⁻¹' actualFixedAlphaOriginalPhaseWindow i Φ (-a)
    let F := actualFixedAlphaOriginalNativeTurn i Φ a
    let B := actualFixedAlphaOriginalNativeTurn i Φ (-a)
    IsOpen O ∧ IsOpen V ∧ ContDiffOn ℝ ∞ F O ∧ ContDiffOn ℝ ∞ B V ∧
    MapsTo F O V ∧ MapsTo B V O ∧ LeftInvOn B F O ∧ LeftInvOn F B V ∧
    ∀r y,y∈(chartAt Y i).target →
      let p := actualOriginalFixedAlphaPhaseEquiv (0,r,y)
      p∈O ∧ p∈V ∧ F p=p ∧ B p=p := by
  intro O V F B
  let χ:=chartAt Y i
  let L := actualOriginalFixedAlphaPhaseEquiv
  let M := RModel.prod (RModel.prod PC)
  let dom : Set P := {q | q.2.2∈χ.target}
  have domo : IsOpen dom := χ.open_target.preimage (continuous_snd.comp continuous_snd)
  have idx : ContMDiff M PC ∞ (fun q : P=>q.2.2) := contMDiff_snd.comp contMDiff_snd
  have ang : ContMDiffOn M PC ∞ (fun q : P=>χ.symm q.2.2) dom :=
    (contMDiffOn_chart_symm (I:=PC) (x:=i)).comp idx.contMDiffOn (fun _ h=>h)
  have motionS (b : ℝ) : ContMDiffOn M PC ∞ (actualFixedAlphaOriginalAngleMotion i Φ b) dom := by
    have timeS : ContMDiff M RModel ∞ (fun q : P=>b*(q.2.1*q.1)) :=
      contMDiff_const.mul ((contMDiff_fst.comp contMDiff_snd).mul contMDiff_fst)
    exact smooth.comp_contMDiffOn (ang.prodMk timeS.contMDiffOn)
  have room (b : ℝ) : IsOpen (actualFixedAlphaOriginalPhaseWindow i Φ b) ∧
      ContDiffOn ℝ ∞ (actualFixedAlphaOriginalPhaseTurn i Φ b) (actualFixedAlphaOriginalPhaseWindow i Φ b) := by
    refine ⟨(motionS b).continuousOn.isOpen_inter_preimage domo χ.open_source,?_⟩
    have ch : ContMDiffOn M PC ∞
        (fun q=>χ (actualFixedAlphaOriginalAngleMotion i Φ b q)) (actualFixedAlphaOriginalPhaseWindow i Φ b) :=
      (contMDiffOn_chart (I:=PC) (x:=i)).comp ((motionS b).mono (fun _ h=>h.1)) (fun _ h=>h.2)
    have chSelf : ContMDiffOn 𝓘(ℝ,P) PC ∞
        (fun q=>χ (actualFixedAlphaOriginalAngleMotion i Φ b q)) (actualFixedAlphaOriginalPhaseWindow i Φ b) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact ch
    exact contDiff_fst.contDiffOn.prodMk
      ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk (contMDiffOn_iff_contDiffOn.mp chSelf))
  have inverse (b : ℝ) (q : P) (hq : q∈actualFixedAlphaOriginalPhaseWindow i Φ b) :
      actualFixedAlphaOriginalPhaseTurn i Φ b q∈actualFixedAlphaOriginalPhaseWindow i Φ (-b) ∧
      actualFixedAlphaOriginalPhaseTurn i Φ (-b) (actualFixedAlphaOriginalPhaseTurn i Φ b q)=q := by
    let m := actualFixedAlphaOriginalAngleMotion i Φ b q
    let q' := actualFixedAlphaOriginalPhaseTurn i Φ b q
    have ms : m∈χ.source := hq.2
    have back : actualFixedAlphaOriginalAngleMotion i Φ (-b) q'=χ.symm q.2.2 := by
      change Φ (χ.symm (χ m),-b*(q.2.1*q.1))=χ.symm q.2.2
      rw [χ.left_inv ms]
      change Φ (Φ (χ.symm q.2.2,b*(q.2.1*q.1)),-b*(q.2.1*q.1))=_
      rw [←grp,show b*(q.2.1*q.1)+ -b*(q.2.1*q.1)=0 by ring,zero]
    refine ⟨⟨χ.map_source ms,back.symm ▸ χ.map_target hq.1⟩,?_⟩
    change (q.1,q.2.1,χ (actualFixedAlphaOriginalAngleMotion i Φ (-b) q'))=q
    rw [back,χ.right_inv hq.1]
  have turnC (b : ℝ) :
      ContDiffOn ℝ ∞ (actualFixedAlphaOriginalNativeTurn i Φ b)
        (L.symm ⁻¹' actualFixedAlphaOriginalPhaseWindow i Φ b) :=
    L.contDiff.comp_contDiffOn ((room b).2.comp L.symm.contDiff.contDiffOn (fun _ h=>h))
  have move (b : ℝ) : MapsTo (actualFixedAlphaOriginalNativeTurn i Φ b)
      (L.symm ⁻¹' actualFixedAlphaOriginalPhaseWindow i Φ b)
      (L.symm ⁻¹' actualFixedAlphaOriginalPhaseWindow i Φ (-b)) := by
    intro z hz
    change L.symm (L (actualFixedAlphaOriginalPhaseTurn i Φ b (L.symm z)))∈
      actualFixedAlphaOriginalPhaseWindow i Φ (-b)
    rw [L.symm_apply_apply]
    exact (inverse b _ hz).1
  have inv (b : ℝ) : LeftInvOn (actualFixedAlphaOriginalNativeTurn i Φ (-b))
      (actualFixedAlphaOriginalNativeTurn i Φ b) (L.symm ⁻¹' actualFixedAlphaOriginalPhaseWindow i Φ b) := by
    intro z hz
    change L (actualFixedAlphaOriginalPhaseTurn i Φ (-b) (L.symm
      (L (actualFixedAlphaOriginalPhaseTurn i Φ b (L.symm z)))))=z
    rw [L.symm_apply_apply,(inverse b _ hz).2,L.apply_symm_apply]
  refine ⟨(room a).1.preimage L.symm.continuous,(room (-a)).1.preimage L.symm.continuous,
    turnC a,turnC (-a),move a,by simpa only [neg_neg] using move (-a),
    inv a,by simpa only [neg_neg] using inv (-a),?_⟩
  intro r y hy
  have atZero (b : ℝ) : (0,r,y)∈actualFixedAlphaOriginalPhaseWindow i Φ b ∧
      actualFixedAlphaOriginalPhaseTurn i Φ b (0,r,y)=(0,r,y) := by
    have z : actualFixedAlphaOriginalAngleMotion i Φ b (0,r,y)=χ.symm y := by
      simp [actualFixedAlphaOriginalAngleMotion,χ,zero]
    exact ⟨⟨hy,z.symm ▸ χ.map_target hy⟩,by
      change (0,r,χ (actualFixedAlphaOriginalAngleMotion i Φ b (0,r,y)))=_
      rw [z,χ.right_inv hy]⟩
  refine ⟨?_,?_,?_,?_⟩
  · change L.symm (L (0,r,y))∈actualFixedAlphaOriginalPhaseWindow i Φ a
    rw [L.symm_apply_apply];exact (atZero a).1
  · change L.symm (L (0,r,y))∈actualFixedAlphaOriginalPhaseWindow i Φ (-a)
    rw [L.symm_apply_apply];exact (atZero (-a)).1
  · change L (actualFixedAlphaOriginalPhaseTurn i Φ a (L.symm (L (0,r,y))))=_
    rw [L.symm_apply_apply,(atZero a).2]
  · change L (actualFixedAlphaOriginalPhaseTurn i Φ (-a) (L.symm (L (0,r,y))))=_
    rw [L.symm_apply_apply,(atZero (-a)).2]

variable {M : Type*} [TopologicalSpace M]

theorem the_same_actual_negative_alpha_turn_reproduces_the_literal_physical_final_graph_event_as_a_germ
    (i : C) (Φ : C×ℝ→C) (zero : ∀ y,Φ (y,0)=y)
    (grp : ∀y r s,Φ (y,r+s)=Φ (Φ (y,r),s))
    (X₀ : X→M) (s : W→M) (v : W→ℝ) (leanAngle : W→C) (x : W)
    (actual : ∀ᶠ y in 𝓝 x,
      s y=X₀ (originalChargedNativePhaseVector (v y,actualEndFixedAlphaRadius y,chartAt Y i (leanAngle y))) ∧
      Φ (leanAngle y,actualEndFixedAlphaRadius y*v y)=(chartAt Y i).symm (actualEndFixedAlphaDirection y)) :
    s=ᶠ[𝓝 x]X₀ ∘ actualFixedAlphaOriginalNativeTurn i Φ (-1) ∘ actualGraphTiltedRepackImmersion v := by
  filter_upwards [actual] with y hy
  let r := actualEndFixedAlphaRadius y
  let a := actualEndFixedAlphaDirection y
  have returned : Φ ((chartAt Y i).symm a,-(r*v y))=leanAngle y := by
    rw [←hy.2,←grp,add_neg_cancel,zero]
  have coordinates :
      actualOriginalFixedAlphaPhaseEquiv.symm (actualGraphTiltedRepackImmersion v y)=(v y,r,a) := by
    rfl
  rw [hy.1]
  change X₀ (originalChargedNativePhaseVector (v y,r,chartAt Y i (leanAngle y)))=
    X₀ (actualOriginalFixedAlphaPhaseEquiv
      (actualFixedAlphaOriginalPhaseTurn i Φ (-1)
        (actualOriginalFixedAlphaPhaseEquiv.symm (actualGraphTiltedRepackImmersion v y))))
  rw [coordinates]
  have moved : actualFixedAlphaOriginalAngleMotion i Φ (-1) (v y,r,a)=leanAngle y := by
    simpa only [actualFixedAlphaOriginalAngleMotion,neg_mul,one_mul] using returned
  change _=X₀ (actualOriginalFixedAlphaPhaseEquiv (v y,r,chartAt Y i (actualFixedAlphaOriginalAngleMotion i Φ (-1) (v y,r,a))))
  rw [moved]
  rfl

#print axioms the_original_fixed_alpha_room_has_two_actual_smooth_directions_which_move_only_its_own_physical_angle
#print axioms the_same_actual_negative_alpha_turn_reproduces_the_literal_physical_final_graph_event_as_a_germ
end
end EMClassification.Tod3.C30RSeatFlux
