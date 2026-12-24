import C30RSeatSpin.OriginalPhysicalTheOneMeasuredGaussSpinDoubleWithItsActualFiniteCrossingsPaysTheOriginalDiracEqualityR4

/-! The true finite seam defining function is already determined by the
same registered crossings and their exact old angle reader. This exports
the actual smooth cutoff before any measurable Dirac estimate or choice
of Gauss normal. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Function Filter Topology MeasureTheory Matrix Tod4 RestHarmonic RestNewton
  SpinClifford SpinEnd SpinRegularization PairedGeometry Recovery ChartCovariance SwitchedFlux SpinWeak SpinCompactness SpatialChartCovariance
open EMClassification.PairedFlux EMClassification.Tod3.SpinObstruction
  EMClassification.Tod3.SpinObstruction.C30RSeatSpin EMClassification.Tod3.SpinEnd.C30RSeatSpin
open scoped Topology ContDiff Manifold Matrix ENNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "E" => SpaceTimeModel
local notation "V" => SpaceModel
local notation "Ω" => (ℝ×ℝ)
local notation "PC" => 𝓘(ℝ,Ω)
local notation "ax" => EMClassification.Tod3.C30RSeatFlux.originalCylinderAxisCL

private def c30rTod2OriginalFiniteNormalScaleEquiv (c:ℝ)(cp:c≠0):ℝ≃L[ℝ]ℝ where
  toLinearEquiv:={
    toFun:=fun x=>c*x
    invFun:=fun x=>c⁻¹*x
    left_inv:=by intro x; change c⁻¹*(c*x)=x;rw [←mul_assoc,inv_mul_cancel₀ cp,one_mul]
    right_inv:=by intro x; change c*(c⁻¹*x)=x;rw [←mul_assoc,mul_inv_cancel₀ cp,one_mul]
    map_add':=mul_add c
    map_smul':=by intro b x;change c*(b*x)=b*(c*x);ring}
  continuous_toFun:=continuous_const.mul continuous_id
  continuous_invFun:=continuous_const.mul continuous_id

variable {M S X J Z:Type*}
  [TopologicalSpace M][ChartedSpace E M][IsManifold STModel ∞ M]
  [TopologicalSpace S][ChartedSpace V S][IsManifold CutModel ∞ S]
  [TopologicalSpace X][ChartedSpace V X][IsManifold CutModel ∞ X][T2Space X]
  [Fintype J][TopologicalSpace Z] {H:ClassificationInput (M:=M) (S:=S)}{τ:ℝ}
local notation "Q" => (C30RBase H)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8500000 in
theorem c30rTod2_the_exact_same_native_finite_crossings_have_their_actual_signed_cutoff_with_their_original_room_and_radial_slots_before_any_dirac_choice
    (N:RestActualOriginalPhysicalEndReceipt H τ)(Qe:ActualNormalizedErnstPotentials H)(θ:ℝ)(w:Q→ℝ)
    (Y:J→Type*)[∀i,TopologicalSpace (Y i)][∀i,Nonempty (Y i)][∀i,CompactSpace (Y i)]
    (ch:∀i,ChartedSpace Ω (Y i))(e:∀i,OpenPartialHomeomorph Q (ℝ×Y i))
    (T:C30RTod2ActualFinitePhysicalRoomTable N Qe θ w Y ch e)
    (U:Set X)(Uo:IsOpen U)(ρ:X≃ₜX)(r:X→ℝ)(pr:X→Z)(old:Q→Z)(V₀:J→Set Z)
    (B:C30RTod2TheActualFullFiniteCrossingAtlas N Qe θ w Y ch e T U Uo ρ r pr old V₀)
    (roomSmooth:∀j,ContMDiffOn CutModel NativeSpaceModel ∞ (B.K j).chart (B.K j).chart.source ∧
      ContMDiffOn NativeSpaceModel CutModel ∞ (B.K j).chart.symm (B.K j).chart.target)
    (side:U={x|0<r x})(rcont:Continuous r)
    (inv:∀x,ρ (ρ x)=x)(flip:∀x,r (ρ x)= -r x)(fixed:∀x,r x=0→ρ x=x)
    (oldR:∀x,pr (ρ x)=pr x)(endDisj:Pairwise (fun i j=>Disjoint (V₀ i) (V₀ j)))
    (angF:letI:=ch; ∀i (p:Y i),ContMDiffOn PC PC ∞ (chartAt Ω p) (chartAt Ω p).source)
    (angB:letI:=ch; ∀i (p:Y i),ContMDiffOn PC PC ∞ (chartAt Ω p).symm (chartAt Ω p).target) :
    ∃Dface:ActualPhysicalSphericalSeamNormalCover X J U,
      Dface.O=B.rooms ∧ (∀i x,Dface.t i x=8*r x) ∧ ContMDiff CutModel RModel ∞ Dface.signed ∧
      (∀x,Dface.signed (ρ x)= -Dface.signed x) ∧
      ∀x,Dface.signed x=0↔x∉U ∧ ρ x∉U:=by
  classical
  subst U
  let U:Set X:={x|0<r x}
  letI:∀j,ChartedSpace Ω (Y j):=ch
  letI:Nonempty U:=B.positivePoints
  have writer(j:J)(y:Y j)(q:ℝ)(hq:q∈Ioo (-(1/2:ℝ)) (1/2)):
    ∃(V₁:Set (Y j×ℝ))(K:OpenPartialHomeomorph X V)(a₀:OpenPartialHomeomorph (Y j) Ω)(L:(ℝ×Ω)≃L[ℝ]V),
      IsOpen V₁ ∧ (y,q)∈V₁ ∧
      ContMDiffOn NativeSpaceModel NativeSpaceModel ∞ K K.source ∧
      ContMDiffOn NativeSpaceModel NativeSpaceModel ∞ K.symm K.target ∧
      ContMDiffOn PC PC ∞ a₀ a₀.source ∧
      ∀z∈V₁,∃ hz:z.2∈Ioo (-(1/2:ℝ)) (1/2),z.1∈a₀.source ∧
        L (z.2,a₀ z.1)∈K.target ∧ ((B.J j).symm (z.1,⟨z.2,hz⟩)).val=K.symm (L (z.2,a₀ z.1)):=by
    obtain ⟨m,mem,hit⟩:=T.covers j y
    let ix:Σ i,↥(T.marks i):=⟨j,⟨m,mem⟩⟩
    let a₀:=B.angle ix
    let K:=(B.K ix).chart
    obtain ⟨src,_,af,_,Ks,Kt,_,Kread,_,_,_,_,_,_,_,_,_,_⟩:=B.actual ix
    have ap:0<2*T.a j:=mul_pos (by norm_num) (T.ap j)
    let L:=((c30rTod2OriginalFiniteNormalScaleEquiv (2*T.a j) ap.ne').prodCongr
      (ContinuousLinearEquiv.refl ℝ Ω)).trans originalCylinderAxisCL.symm
    let V₁:=a₀.source×ˢIoo (-(1/2:ℝ)) (1/2)
    refine ⟨V₁,K,a₀,L,a₀.open_source.prod isOpen_Ioo,⟨src.symm ▸ hit,hq⟩,(roomSmooth ix).1,(roomSmooth ix).2,af,?_⟩
    intro z hz
    let x: B.rooms j := (B.J j).symm (z.1,⟨z.2,hz.2⟩)
    have xx:B.J j x=(z.1,⟨z.2,hz.2⟩):=(B.J j).apply_symm_apply _
    have xk:x.val∈K.source:=(Ks _).mpr ⟨x.property,by rw [xx];exact hz.1⟩
    have eq:K x.val=L (z.2,a₀ z.1):=by
      apply originalCylinderAxisCL.injective
      have e₁:=Kread x
      rw [xx] at e₁
      change ax (K x.val)=ax (originalCylinderAxisCL.symm (2*T.a j*z.2,a₀ z.1))
      rw [originalCylinderAxisCL.apply_symm_apply]
      exact e₁
    exact ⟨hz.2,hz.1,eq ▸ K.map_source xk,eq ▸ (K.left_inv xk).symm⟩

  obtain ⟨Dface,ι,rooms,time,sm,_,odd,zero,_⟩:=
    the_one_actual_signed_physical_room_atlas_builds_its_own_smooth_global_cutoff_and_entire_finite_Dirac_band_in_the_same_native_angular_charts
      r rcont ρ inv flip fixed pr oldR V₀ endDisj B.rooms B.roomOpen B.roomDisjoint B.J B.radial B.roomMark B.roomCover angF angB writer
  exact ⟨Dface,rooms,time,sm,odd,zero⟩

end
end EMClassification.Tod3.C30RSeatFlux
#print axioms EMClassification.Tod3.C30RSeatFlux.c30rTod2_the_exact_same_native_finite_crossings_have_their_actual_signed_cutoff_with_their_original_room_and_radial_slots_before_any_dirac_choice
