import C30RSeatEndsTod6.C30RSeatEndsTheTrueStationaryProductLiftsTheInverseOfItsActualZeroTimeEndReferenceSmoothlyOnTheWholeNativeRadiusAndAngleRoomR4
import C30RTod5TheSameBalancedMixedEndHasAnActualWholeAffineClockReadingEveryPhysicalPositiveNormalPairAndItsExactOrbitDepthR2

namespace EMClassification.Tod4
open Set Filter Function Topology C30RSeatEnds WedgeEdge ClassificationInput
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private def actualPhysicalNegativeLogRoom:OpenPartialHomeomorph ℝ ℝ where
  toFun:=fun r=> -Real.log r
  invFun:=fun s=>Real.exp (-s)
  source:=Ioi 0
  target:=univ
  map_source':=fun _ _=>mem_univ _
  map_target':=fun _ _=>Real.exp_pos _
  left_inv':=fun r hp=>by rw [neg_neg,Real.exp_log hp]
  right_inv':=fun s _=>by rw [Real.log_exp,neg_neg]
  open_source:=isOpen_Ioi
  open_target:=isOpen_univ
  continuousOn_toFun:=(Real.continuousOn_log.mono (fun _ h=>h.ne')).neg
  continuousOn_invFun:=(Real.continuous_exp.comp continuous_neg).continuousOn

variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S][ChartedSpace SpaceModel S][IsManifold STModel ∞ M][IsManifold CutModel ∞ S]
 [T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- The smoothness is about the *new* exact normalized time-zero
reference, not about a possibly only continuous angular phase in the
old counted logarithm. The original spacetime's actual stationary
quotient pays both directions through any truly invertible native
four-dimensional material room on the new reference. -/
theorem c30rTod5_the_same_late_balanced_zero_clock_reference_has_its_actual_smooth_logarithmic_orbit_chart_from_its_own_spacetime_inverse
    {H:ClassificationInput (M:=M) (S:=S)}{C:Type*}[TopologicalSpace C][ChartedSpace (ℝ×ℝ) C]
    [IsManifold (𝓘(ℝ,ℝ×ℝ)) ∞ C]
    (J:ℝ×(ℝ×C)→M)(P:StationaryFlow C)
    (ps:ContMDiff (RModel.prod 𝓘(ℝ,ℝ×ℝ)) 𝓘(ℝ,ℝ×ℝ) ∞ (fun z:ℝ×C=>P.eval z.1 z.2))
    (ε:ℝ)(ep:0<ε)
    (flight:∀r∈Ioo (0:ℝ) ε,∀w:ℝ×C,∀s,J (r,w.1+s,P.eval s w.2)=H.flow.eval s (J (r,w)))
    (k:OpenPartialHomeomorph (OrbitSpace H.flow H.outside) (ℝ×C))(l:ℝ)
    (target:k.target=Ioi l×ˢ(univ:Set C))
    (read:∀s>l,∀y:C,∃h:J (Real.exp (-s),0,y)∈H.outside,
      k.symm (s,y)=H.actualOrbitProjection ⟨J (Real.exp (-s),0,y),h⟩)
    (δ:ℝ)(δp:0<δ)
    (rooms:∀r∈Ioo (0:ℝ) δ,∀y:C,
      ∃U:OpenPartialHomeomorph (ℝ×(ℝ×C)) M,
        (r,0,y)∈U.source ∧ EqOn J U U.source ∧
        ContMDiffAt (RModel.prod (RModel.prod 𝓘(ℝ,ℝ×ℝ))) STModel ∞ J (r,0,y) ∧
        ContMDiffAt STModel (RModel.prod (RModel.prod 𝓘(ℝ,ℝ×ℝ))) ∞ U.symm (J (r,0,y))) :
    letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
    let A:=RModel.prod 𝓘(ℝ,ℝ×ℝ)
    ∀s>max (max l (-Real.log ε)) (-Real.log δ),∀y:C,
      ContMDiffAt A CutModel ∞ k.symm (s,y) ∧ ContMDiffAt CutModel A ∞ k (k.symm (s,y)) := by
  classical
  letI:ChartedSpace SpaceModel (OrbitSpace H.flow H.outside):=H.actualOrbitChartedSpace
  intro A s h y
  let e:=actualPhysicalNegativeLogRoom.prod (OpenPartialHomeomorph.refl C)
  let B:=e.trans k.symm
  let r:=Real.exp (-s)
  let z:ℝ×C:=(s,y)
  let x:ℝ×C:=(r,y)
  have p:r>0:=Real.exp_pos _
  have h₀:l<s:=((le_max_left _ _).trans (le_max_left _ _)).trans_lt h
  have atLog : e x=z:=by change (-Real.log (Real.exp (-s)),y)=(s,y);rw [Real.log_exp,neg_neg]
  have zx:z∈k.target:=by rw [target];exact ⟨h₀,mem_univ _⟩
  have xx:x∈e.source:=⟨p,mem_univ _⟩
  have bx:x∈B.source:=by
    refine ⟨xx,?_⟩
    change e x∈k.target
    rw [atLog]
    exact zx
  have Bk:B x=k.symm z:=congrArg k.symm atLog
  have short(b:ℝ)(bp:0<b)(h:-Real.log b<s):r<b:=by
    rw [show r=Real.exp (-s) from rfl,←Real.exp_log bp]
    exact Real.exp_lt_exp.mpr (by linarith only [h])
  have re:r<ε:=short ε ep (((le_max_right _ _).trans (le_max_left _ _)).trans_lt h)
  have rd:r<δ:=short δ δp ((le_max_right _ _).trans_lt h)
  obtain ⟨U,uz,ueq,paid⟩:=rooms r ⟨p,rd⟩ y
  have ref:∀ᶠ w:ℝ×C in 𝓝 x,∃ h:J (w.1,0,w.2)∈H.outside,
      B w=H.actualOrbitProjection ⟨J (w.1,0,w.2),h⟩:=by
    filter_upwards [B.open_source.mem_nhds bx] with w hw
    have rp:0<w.1:=hw.1.1
    have aa:-Real.log w.1>l:=by
      have hit:e w∈k.target:=hw.2
      rw [target] at hit
      exact hit.1
    have rEq:Real.exp (-(-Real.log w.1))=w.1:=by rw [neg_neg,Real.exp_log rp]
    obtain ⟨h',s'⟩:=read (-Real.log w.1) aa w.2
    have h:J (w.1,0,w.2)∈H.outside:=rEq ▸ h'
    refine ⟨h,s'.trans (congrArg H.actualOrbitProjection (Subtype.ext ?_))⟩
    exact congrArg (fun p:ℝ=>J (p,0,w.2)) rEq
  have axis:∀ᶠ w:ℝ×(ℝ×C) in 𝓝 (r,(0,y)),
      H.flow.eval (1*w.2.1) (J (w.1,0,P.eval (-w.2.1) w.2.2))=J w:=by
    have op:IsOpen {z:ℝ×(ℝ×C)|z.1∈Ioo (0:ℝ) ε}:=isOpen_Ioo.preimage continuous_fst
    filter_upwards [op.mem_nhds (show (r,(0,y))∈{z:ℝ×(ℝ×C)|z.1∈Ioo (0:ℝ) ε} from ⟨p,re⟩)] with w hw
    have h:=flight w.1 hw (0,P.eval (-w.2.1) w.2.2) w.2.1
    have back:P.eval w.2.1 (P.eval (-w.2.1) w.2.2)=w.2.2:=by rw [←P.add,add_neg_cancel,P.zero]
    simpa only [zero_add,one_mul,back] using h.symm
  obtain ⟨f,back,_,_,_,_,_⟩:=
    the_genuine_four_dimensional_positive_material_exponential_room_of_an_original_end_gives_both_smooth_directions_of_its_true_radial_and_angular_quotient_chart_and_the_literal_physical_inverse_radius
      H P 1 J U B r y bx uz ueq paid.1 paid.2 ps ref axis
  let ex:ℝ×C→ℝ×C:=fun w=>(Real.exp (-w.1),w.2)
  let log:ℝ×C→ℝ×C:=fun w=>(-Real.log w.1,w.2)
  have exs:ContMDiffAt A A ∞ ex z:=by
    have d:ContMDiffAt RModel RModel ∞ Real.exp (-s):=contMDiffAt_iff_contDiffAt.mpr Real.contDiff_exp.contDiffAt
    exact (d.comp z ((show ContMDiffAt A RModel ∞ (Prod.fst:ℝ×C→ℝ) z from contMDiffAt_fst).neg)).prodMk contMDiffAt_snd
  have logs:ContMDiffAt A A ∞ log x:=by
    have d:ContMDiffAt RModel RModel ∞ Real.log r:=contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr p.ne')
    have dx:ContMDiffAt A RModel ∞ (Prod.fst:ℝ×C→ℝ) x:=contMDiffAt_fst
    have dy:ContMDiffAt A 𝓘(ℝ,ℝ×ℝ) ∞ (Prod.snd:ℝ×C→C) x:=contMDiffAt_snd
    exact (d.comp x dx).neg.prodMk dy
  have eq:k.symm=B∘ex:=by
    funext w
    change k.symm w=k.symm (e (ex w))
    have h:e (ex w)=w:=by change (-Real.log (Real.exp (-w.1)),w.2)=w;rw [Real.log_exp,neg_neg,Prod.mk.eta]
    rw [h]
  have eq' : k=ᶠ[𝓝 (k.symm z)] log∘B.symm:=by
    apply Eventually.of_forall
    intro q
    change k q=e (e.symm (k q))
    exact (e.right_inv ⟨mem_univ _,mem_univ _⟩).symm
  have der₁:ContMDiffAt A CutModel ∞ k.symm z:=eq.symm ▸ (f.comp z exs)
  have b1:ContMDiffAt CutModel A ∞ B.symm (k.symm z):=Bk ▸ back
  have identity:B.symm (k.symm z)=x:=Bk ▸ B.left_inv bx
  have b2:ContMDiffAt A A ∞ log (B.symm (k.symm z)):=identity.symm ▸ logs
  exact ⟨der₁,(b2.comp _ b1).congr_of_eventuallyEq eq'⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_late_balanced_zero_clock_reference_has_its_actual_smooth_logarithmic_orbit_chart_from_its_own_spacetime_inverse
