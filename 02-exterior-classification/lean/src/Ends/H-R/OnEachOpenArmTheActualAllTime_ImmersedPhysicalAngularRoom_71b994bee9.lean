import C30RSeatEndsEachActualArmGainOfThePartlyMissingOriginalSectionIsJointlySmoothInItsOwnPhysicalAngularImmersionForTheStationaryTimeAndTheMovingAngle
import C30RSeatEndsThePhysicalStationaryTranslationOfOneActualNormalFibreIsUnaffectedByChangingItsOriginalSourceAndReceivingLocalReadersR2
open Set Filter Function Topology TopologicalSpace
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4 Tod3.RestHarmonic WedgeEdge
noncomputable section
local notation "Ω" => (ℝ×ℝ)
local notation "E₀" => SpaceTimeModel
variable {M S:Type*}[TopologicalSpace M][ChartedSpace E₀ M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The multiplier is carried by this very arm, with the angular scale
read in the same original marked immersion, not a new smooth gauge. -/
def actualSameArmHasSmoothOriginalMultiplier {H:ClassificationInput (M:=M) (S:=S)}
    (R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)
    (C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→P s y∈C)(A:Set ↥c.val)(av:A⊆Subtype.val ⁻¹' C)
    (κ:ℝ)(w:↥c.val→ℝ):Prop:=
    ∃ch:ChartedSpace Ω C,letI:ChartedSpace Ω C:=ch
    let I:=𝓘(ℝ,Ω);let Z:=RModel.prod I;let q:=fun y:C=>y.val.val.point
    let motion:=fun z:ℝ×C=>(⟨P z.1 z.2.val,inv _ _ z.2.property⟩:C)
    IsManifold I ∞ C ∧ ContMDiff I STModel ∞ q ∧
    (∀y:C,∀l:Ω,l≠0→0<H.actualOrdinarySectionForm q y l l) ∧
    ContMDiff Z I ∞ motion ∧ ∃v:C→ℝ,ContMDiff I RModel ∞ v ∧ (∀y,0<v y) ∧
      (∀y:↥c.val,∀hy:y∈A,w y=v ⟨y.val,av hy⟩) ∧
      ContMDiff Z RModel ∞ (fun z:ℝ×C=>Real.exp (κ*z.1)*v z.2/v (motion z))

theorem the_one_genuine_open_arm_reads_its_all_time_measured_multiplier_in_the_actual_smooth_angular_source_of_that_very_glued_normal_tube
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
    (P:ℝ→edgeOf R.sectionSet→edgeOf R.sectionSet)(k:edgeOf R.sectionSet→Bool×(M×E₀))
    (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)
    (up:Bool)(C:Set (edgeOf R.sectionSet))(inv:∀s y,y∈C→P s y∈C)(T a:ℝ)(hk:0<Real.log a/T)
    (B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)(h:H.originalPhysicalSeparatedDoubleSurface→ℝ)
    (K:Set ↥C)(D:↥C→Set ↥C)(write:↥C→Ω×↥C→M)
    (reg:ActualNamedRegisteredOriginalArmWithAllPhysicalFlights R P k U b up C inv T a B h K D write)
    (F:StationaryFlow ↥c.val)(fr:∀s y,(F.eval s y).val=P s y.val)
    (A:Set ↥c.val)(av:A⊆Subtype.val ⁻¹' C)(iv:∀s y,F.eval s y∈A↔y∈A)
    (f:Ω×↥c.val→M)
    (read:∀i:↥C,∀y:↥c.val,(hy:y∈A)→let a:↥C:=⟨y.val,av hy⟩;a∈D i→
      ∀ᶠ n:Ω in 𝓝 0,0<n.1→0<n.2→f (n,y)=write i (n,a)):
    let κ:=Real.log a/T
    ∃w:↥c.val→ℝ,ContinuousOn w A ∧ (∀y,0<w y) ∧ actualSameArmHasSmoothOriginalMultiplier R c P C inv A av κ w ∧ ∀s y,y∈A→sameStationaryNormalFibre H.flow.eval F.eval f s y
      (Real.exp (κ*s)*w y/w (F.eval s y)):=by
  classical
  intro κ
  let χ:=fun (s:ℝ)(y:C)=>(⟨P (orientedStationaryTime up s) y.val,inv _ _ y.property⟩:C)
  obtain ⟨ch,man,feet,screen,cs,v,vs,vp,_,law⟩:=the_actual_named_arm_of_the_original_partly_missing_end_owns_its_jointly_smooth_positive_normal_gain_in_its_very_own_immersed_physical_angle_with_the_original_two_flights R P k U b up C inv T a hk B h K D write reg
  letI :ChartedSpace Ω C:=ch
  letI :IsManifold 𝓘(ℝ,Ω) ∞ C:=man
  have vc:Continuous v:=vs.continuous
  have center(i:C):i∈D i:=by
    obtain ⟨ch,man,_,_,_,_,_,_,_,_,_,_,views,_⟩:=reg
    letI :ChartedSpace Ω C:=ch
    letI :IsManifold 𝓘(ℝ,Ω) ∞ C:=man
    obtain ⟨d,l,v,_,_,_,_,_,_,m,_,ctr,_⟩:=views
    rw [←m]
    exact (ctr i).2
  let w:=fun y:↥c.val=>if hy:y.val∈C then v ⟨y.val,hy⟩ else 1
  have wp(y:↥c.val):0<w y:=by dsimp only [w];split <;> first | exact vp _ | exact zero_lt_one
  have cw:ContinuousOn w A:=by
    apply continuousOn_iff_continuous_restrict.mpr
    let lift:↥A→C:=fun y=>⟨y.val.val,av y.property⟩
    have lc:Continuous lift:=Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    have e:A.restrict w=v ∘ lift:=by funext y;exact dif_pos (av y.property)
    change Continuous (A.restrict w)
    rw [e];exact vc.comp lc
  refine ⟨w,cw,wp,?_,?_⟩
  · let I:=𝓘(ℝ,Ω);let Z:=RModel.prod I
    let move:=fun z:ℝ×C=>(⟨P z.1 z.2.val,inv _ _ z.2.property⟩:C)
    have os:ContMDiff RModel RModel ∞ (orientedStationaryTime up):=by
      cases up
      · exact contMDiff_id.neg
      · exact contMDiff_id
    have moved:ContMDiff Z I ∞ move:=by
      have r:=cs.comp ((os.comp (contMDiff_fst (I:=RModel) (J:=I))).prodMk (contMDiff_snd (I:=RModel) (J:=I)))
      have eq:(fun z:ℝ×C=>χ (orientedStationaryTime up z.1) z.2)=move:=by
        funext z
        apply Subtype.ext
        change P (orientedStationaryTime up (orientedStationaryTime up z.1)) z.2.val=P z.1 z.2.val
        cases up <;> simp [orientedStationaryTime]
      rw [←eq]
      exact r
    refine ⟨ch,man,feet,screen,moved,v,vs,vp,fun y hy=>dif_pos (av hy),?_⟩
    have ex:ContMDiff Z RModel ∞ (fun z:ℝ×C=>Real.exp (κ*z.1)):=Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_fst)
    exact (ex.mul (vs.comp contMDiff_snd)).div₀ (vs.comp moved) (fun z=>(vp _).ne')
  intro s y hy
  let t:=orientedStationaryTime up s
  let i:C:=⟨y.val,av hy⟩
  have hj:F.eval s y∈A:=(iv s y).mpr hy
  let j:C:=⟨(F.eval s y).val,av hj⟩
  have twice:orientedStationaryTime up t=s:=by cases up <;> simp [t,orientedStationaryTime]
  have chi:χ t i=j:=Subtype.ext ((congrArg (fun l=>P l y.val) twice).trans (fr s y).symm)
  have rate:(if up then Real.exp (κ*t) else (Real.exp (κ*t))⁻¹)=Real.exp (κ*s):=by
    cases up <;> simp [t,orientedStationaryTime,mul_neg,Real.exp_neg]
  have wi:w y=v i:=by simp [w,i.property,i]
  have wj:w (F.eval s y)=v j:=by simp [w,j.property,j]
  let g:=Real.exp (κ*s)*w y/w (F.eval s y)
  have gp:0<g:=div_pos (mul_pos (Real.exp_pos _) (wp y)) (wp _)
  apply the_true_stationary_clock_on_one_physical_normal_fibre_is_unchanged_by_reading_it_in_two_other_native_positive_charts H.flow.eval F.eval f s y g gp (fun n=>write i (n,i)) (fun n=>write j (n,j)) (read i y hy (center i)) (read j _ hj (center j))
  have rj:χ t i∈D j:=chi.symm ▸ center j
  have localQ:=law t i j i (center i) rj
  have mt:Tendsto (fun n:Ω=>(n,i)) (𝓝 0) (𝓝 (0,i)):=tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [mt.eventually localQ] with n pay
  intro sa sb
  have out:=pay sa sb
  change H.flow.eval (orientedStationaryTime up t) (write i (n,i))=write j
    ((((if up then Real.exp (κ*t) else (Real.exp (κ*t))⁻¹)*v i/v (χ t i))*n.1,
      n.2/((if up then Real.exp (κ*t) else (Real.exp (κ*t))⁻¹)*v i/v (χ t i))),χ t i) at out
  rw [twice,chi,rate] at out
  change H.flow.eval s (write i (n,i))=write j ((g*n.1,n.2/g),j)
  dsimp only [g]
  rw [wi,wj]
  exact out
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_one_genuine_open_arm_reads_its_all_time_measured_multiplier_in_the_actual_smooth_angular_source_of_that_very_glued_normal_tube
