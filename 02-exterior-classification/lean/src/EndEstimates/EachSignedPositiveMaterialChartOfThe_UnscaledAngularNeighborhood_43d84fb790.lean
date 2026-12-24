import C30RTod6EveryActualCountedPositiveSharpEndComesWithItsWholeUniformHeightEstimateFromTheHeightsOnOneTrueTwoPageRim
import C30RTod6TheRawOriginalFieldsAlreadyRegisteredByTheFinalSectionPayItsSignedPositiveSpacetimeSectorsAndItsLiteralNativeTravelWithoutNewCapData
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Metric Matrix ContinuousLinearMap ClassificationInput WedgeEdge TopologicalSpace Tod4 Tod3.ChartCovariance Tod3.RestHarmonic
open scoped Topology BigOperators Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
private def markBoxSlotMM (t r:ℝ)(v:Ω):E:=t • eAxis 0+r • eAxis 1+c30rTod5LiftArmScreen v
private theorem readMarkBoxSlotMM(t r:ℝ)(v:Ω):
    let z:=markBoxSlotMM t r v
    axisRead 0 z=t ∧ axisRead 1 z=r ∧ axisRead 2 z=v.1 ∧ axisRead 3 z=v.2:=by
  dsimp only
  simp [markBoxSlotMM,c30rTod5LiftArmScreen,eAxis,axisRead]
private theorem readMarkTimeMM(t:ℝ):
    let z:=actualAxisRepack.symm (t,endUnitAxis 0)
    axisRead 0 z=t ∧ axisRead 1 z=1 ∧ axisRead 2 z=0 ∧ axisRead 3 z=0:=by
  let h:=c30rLead14_actualAxisRepack_symm_reads_all_slots (t,endUnitAxis 0)
  exact ⟨h.1,(h.2 0).trans (by simp [endUnitAxis]),(h.2 1).trans (by simp [endUnitAxis]),(h.2 2).trans (by simp [endUnitAxis])⟩
variable {M S Y:Type*}[TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S][TopologicalSpace Y]
  {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
private theorem theTrueCompactPuncturedClockReadsAllItsAdjacentMarksOnOneOpenFootMM
 (N:RestActualOriginalPhysicalEndReceipt H τ)(e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))
 (k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)(X:E→M)(raw:Opens E)(μ ν κ sign lo B:ℝ)(y:Ω)
 (c:c30rTod6TheOriginalPuncturedMaterialClockWorksOnEveryTruePositiveCompactSupport H N e k act X raw μ ν κ sign lo y):
 ∃d>0,∀y'∈ball y d,∀r∈Ioo (0:ℝ) d,∃D:Opens E,
 (∀t∈Icc (-B) B,actualAxisRepack.symm (t,endUnitAxis 0)∈D) ∧
 ∀z∈D,let t:=axisRead 0 z;let r₀:=c30rTod5FiniteZoomMaterialRadius r z;let u:=c30rTod5FiniteZoomMaterialAngle y' r z
 let f:=c30rTod5LiftArmScreen y'+r • actualTwoRatioRindlerShape μ ν κ z
 f∈c30rTod6GenuineTwoOpenPositiveAxes raw ∧
 X f=(N.product (sign*t,e.symm (-Real.log r₀,act.eval (-t) (k.symm u)))).val:=by
  let map₀:=fun p:ℝ×(ℝ×Ω)=>markBoxSlotMM p.1 p.2.1 p.2.2
  let K:Set E:=map₀ '' (Icc (-B) B×ˢ(Icc (0:ℝ) 1×ˢclosedBall (0:Ω) 1))
  have cont:Continuous map₀:=by unfold map₀ markBoxSlotMM c30rTod5LiftArmScreen;fun_prop
  have compact:IsCompact K:=(isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).image cont
  obtain ⟨a,ap,Z,inc,read⟩:=c K compact
  refine ⟨a,ap,?_⟩
  intro y' hy r hr
  let p:=a⁻¹ • (y'-y)
  let move:=fun z:E=>markBoxSlotMM (axisRead 0 z) ((r/a)*axisRead 1 z) (p+(r/a) • (axisRead 2 z,axisRead 3 z))
  have mc:Continuous move:=by unfold move markBoxSlotMM c30rTod5LiftArmScreen;fun_prop
  let D:Opens E:=⟨move ⁻¹' (Z:Set E),Z.isOpen.preimage mc⟩
  refine ⟨D,?_,?_⟩
  · intro t ht
    let z:=actualAxisRepack.symm (t,endUnitAxis 0)
    have h:=readMarkTimeMM t
    have point:move z=markBoxSlotMM t (r/a) p:=by
      dsimp only [move];rw [show axisRead 0 z=t from h.1,show axisRead 1 z=1 from h.2.1,show axisRead 2 z=0 from h.2.2.1,show axisRead 3 z=0 from h.2.2.2,mul_one]
      change markBoxSlotMM t (r/a) (p+(r/a) • (0:Ω))=_
      rw [smul_zero,add_zero]
    change move z∈Z
    apply inc
    rw [point]
    constructor
    · refine ⟨(t,r/a,p),⟨ht,⟨(div_pos hr.1 ap).le,(div_le_one ap).2 hr.2.le⟩,?_⟩,rfl⟩
      change dist p 0≤1
      have dist':‖y'-y‖≤a:=by simpa only [dist_eq_norm] using (mem_ball.mp hy).le
      rw [dist_zero_right,show ‖p‖=‖y'-y‖/a by dsimp [p];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ap),div_eq_mul_inv,mul_comm]]
      exact (div_le_one ap).2 dist'
    · change 0<axisRead 1 (markBoxSlotMM t (r/a) p)
      rw [(readMarkBoxSlotMM t (r/a) p).2.1];exact div_pos hr.1 ap
  · intro z hz
    have hz':move z∈Z:=hz
    have h:=read a ⟨ap,le_rfl⟩ (move z) hz'
    obtain ⟨s₀,s₁,s₂,s₃⟩:=readMarkBoxSlotMM (axisRead 0 z) ((r/a)*axisRead 1 z) (p+(r/a) • (axisRead 2 z,axisRead 3 z))
    change axisRead 0 (move z)=_ at s₀
    change axisRead 1 (move z)=_ at s₁
    change axisRead 2 (move z)=_ at s₂
    change axisRead 3 (move z)=_ at s₃
    have rad:c30rTod5FiniteZoomMaterialRadius a (move z)=c30rTod5FiniteZoomMaterialRadius r z:=by
      unfold c30rTod5FiniteZoomMaterialRadius;rw [s₁];field_simp [ap.ne']
    have ang:c30rTod5FiniteZoomMaterialAngle y a (move z)=c30rTod5FiniteZoomMaterialAngle y' r z:=by
      unfold c30rTod5FiniteZoomMaterialAngle
      rw [s₂,s₃]
      ext <;> simp [p] <;> field_simp [ap.ne'] <;> ring
    have flight:c30rTod5LiftArmScreen y+a • actualTwoRatioRindlerShape μ ν κ (move z)=
        c30rTod5LiftArmScreen y'+r • actualTwoRatioRindlerShape μ ν κ z:=by
      unfold actualTwoRatioRindlerShape
      rw [s₀,s₁,s₂,s₃]
      apply PiLp.ext;intro i
      fin_cases i <;>simp [c30rTod5LiftArmScreen,eAxis,p] <;>field_simp [ap.ne'] <;> ring
    exact ⟨flight ▸ h.1,by simpa only [s₀,rad,ang,flight] using h.2.2.2.symm⟩
/-- The one true time interval can be moved through one whole angular
neighborhood without changing the physical writer or the stationary phase.
The radius and angular width are chosen before the angular point. -/
theorem c30rTod6_the_same_registered_positive_sector_supplies_all_bounded_material_time_lines_on_a_single_unscaled_open_angular_foot_of_its_original_writer
 (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)
 (e:OpenPartialHomeomorph (C30RBase H) (ℝ×Y))(k:OpenPartialHomeomorph Y Ω)(act:StationaryFlow Y)
 (X:E→M)(g:ℝ→Cov2)(g₁:Cov2)(W:Opens E)(κ μ ν sign lo B:ℝ)(y:Ω)(bp:0≤B)
 (original:C30RTod6SamePhysicalPositiveSectorForAnOriginalUncutEnd Qe N e k act X g g₁ W κ μ ν sign lo y):
 ∃S₀:Opens Ω,y∈S₀ ∧ ∃d>0,∀u∈S₀,∀r∈Ioo (0:ℝ) d,∃D:Opens E,
 let f:=fun z:E=>c30rTod5LiftArmScreen u+r • actualTwoRatioRindlerShape μ ν κ z
 let p:=fun z:E=>e.symm (-Real.log (c30rTod5FiniteZoomMaterialRadius r z),act.eval (-(axisRead 0 z)) (k.symm (c30rTod5FiniteZoomMaterialAngle u r z)))
 let G:=c30rTod6OriginalPhysicalPositiveZoom X (c30rGlobalSharpTensor Qe 0) μ ν κ r u
 (∀z∈D,X (f z)=(N.product (sign*axisRead 0 z,p z)).val) ∧ 
 ∀t∈Icc (-B) B,let z:=actualAxisRepack.symm (t,endUnitAxis 0)
 z∈D ∧ ContMDiffAt STModel STModel ∞ X (f z) ∧ IsUnit (G z).det ∧ G z 0 0<0:=by
  obtain ⟨_,foot⟩:=original.1
  obtain ⟨raw,_,_,center,_,_,_,body,_⟩:=foot
  obtain ⟨v,vbody,_⟩:=body
  obtain ⟨a,ap,fl⟩:=theTrueCompactPuncturedClockReadsAllItsAdjacentMarksOnOneOpenFootMM N e k act X raw μ ν κ sign lo B y
    (original.2.2 lo le_rfl raw center)
  obtain ⟨D₀,yD,obs⟩:=original.2.1 B bp
  obtain ⟨idx,near,δ,dp,tmin,tpos,m,_,ca,each,cover,geometry⟩:=obs
  let S₀:Opens Ω:=D₀⊓⟨ball y a,isOpen_ball⟩
  refine ⟨S₀,⟨yD,mem_ball_self ap⟩,min δ a,lt_min dp ap,?_⟩
  intro u hu r hr
  have ua:u∈ball y a:=hu.2
  obtain ⟨D,all,event⟩:=fl u ua r ⟨hr.1,hr.2.trans_le (min_le_right _ _)⟩
  let point:↥D₀:=⟨u,hu.1⟩
  obtain ⟨i,ii,mem⟩:=cover point
  obtain ⟨h₁,h₂,h₃,h₄,Rp,Ap,_,_,_,_,p⟩:=geometry i ii
  have real:=p point mem r ⟨hr.1,hr.2.le.trans (min_le_left _ _)⟩
  dsimp only at real
  let cr:=(2*κ)⁻¹
  let R:=1+(2*B+2)/cr
  let A:=1+(2*B+2)/(ca i)
  let Z:=c30rTod5ClosedRectangularPhysicalComparisonBox B R A
  obtain ⟨Z₀,inc,_,allG⟩:= real.1
  have t0:(0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  refine ⟨D,fun z hz=>(event z hz).2,?_⟩
  intro t ht z
  obtain ⟨tRead,rRead,aRead,bRead⟩:=readMarkTimeMM t
  have inside:z∈Z:=by
    change axisRead 0 z∈Icc (-B) B ∧ axisRead 1 z∈Icc (Real.exp (-R)) (Real.exp R) ∧ axisRead 2 z∈Icc (-A) A ∧ axisRead 3 z∈Icc (-A) A
    change axisRead 0 z=t at tRead
    rw [tRead,rRead,aRead,bRead]
    exact ⟨ht,⟨(Real.exp_le_one_iff).2 (neg_nonpos.mpr Rp.le),(Real.one_le_exp_iff).2 Rp.le⟩,⟨neg_nonpos.mpr Ap.le,Ap.le⟩,⟨neg_nonpos.mpr Ap.le,Ap.le⟩⟩
  have zD:=all t ht
  have reg:=(vbody _ (event z zD).1).1
  exact ⟨zD,reg.1,((allG 0 t0).2.2 z (inc inside)).1,((real.2 0 t0).1 z inside).1.1.trans_lt (neg_lt_zero.mpr tpos)⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.c30rTod6_the_same_registered_positive_sector_supplies_all_bounded_material_time_lines_on_a_single_unscaled_open_angular_foot_of_its_original_writer
