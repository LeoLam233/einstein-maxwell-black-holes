import C30RTod5ContinuityOfTheCompletedMetricAndTheOriginalFutureBalancedFlightGiveTheActualMixedClockApertureOnOnlyThePhysicalQuadrantR5

namespace EMClassification.Tod4
open Set Function Filter Topology Metric
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
local notation "Ω" => (ℝ×ℝ)
local notation "E" => C30RTod5BalancedNormalCoord
local notation "I₄" => 𝓘(ℝ,E)
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
 [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The signed angular neighborhood is only a convenience for obtaining
one open temporal aperture on the actual positive radius and angle
band. The physical time is checked at its own original positive points. -/
theorem c30rTod5_one_true_positive_clock_germ_in_its_completed_coordination_has_one_open_signed_angle_and_positive_diagonal_price
    (H:ClassificationInput (M:=M) (S:=S))
    (F:E→M)(g:E→E→L[ℝ]E→L[ℝ]ℝ)(U:Set E)(Uo:IsOpen U)
    (y₀:Ω)(xU:((0,(0,y₀)):E)∈U)(t ρ:M→ℝ)(κ:ℝ)(kp:0<κ)
    (GQ:Continuous (fun z:↥U×E=>g z.1.val z.2 z.2))
    (GW:Continuous (fun z:↥U×E=>g z.1.val z.2 (1,(-1,0))))
    (zero:∃ν>0,∃h:Ω→L[ℝ]Ω→L[ℝ]ℝ,(∀v,v≠0→0<h v v)∧
       ∀u v:E,g (0,(0,y₀)) u v=ν*(u.1*v.2.1+u.2.1*v.1)+h u.2.2 v.2.2)
    (physical:∀z∈U,0<z.1→0<z.2.1→
      (∃K:OpenPartialHomeomorph E M,z∈K.source∧F=ᶠ[𝓝 z]K∧
        ContMDiffAt I₄ STModel ∞ F z ∧ ContMDiffAt STModel I₄ ∞ K.symm (F z)) ∧
      ∀u v:E,H.g (F z) (mfderiv I₄ STModel F z u) (mfderiv I₄ STModel F z v)=g z u v)
    (reads:∀ᶠ z:E in 𝓝 ((0,(0,y₀)):E),0<z.1→0<z.2.1→
      t (F z)=(Real.log z.1-Real.log z.2.1)/(2*κ)∧ρ (F z)=Real.sqrt (z.1*z.2.1))
    (future:∀ᶠ z:ℝ×Ω in 𝓝 (0,y₀),0<z.1→
      let X:=fun u:ℝ=>F (z.1*Real.exp (κ*u),(z.1*Real.exp (-(κ*u)),z.2))
      FutureCausal H.g H.timeDirection (F (z.1,(z.1,z.2))) (velocity X 0)) :
    ∃ V:Set Ω,IsOpen V ∧ y₀∈V ∧ ∃ r₀>0,∃ b>0,∃ K>0,
      ∀ y∈V,∀r∈Ioo (0:ℝ) r₀,C30RTod5ActualMixedDiagonalPrice H t ρ b K (F (r,(r,y))) := by
  classical
  let x₀:E:=(0,(0,y₀))
  obtain ⟨P,pP,Po,xP⟩:=_root_.mem_nhds_iff.mp reads
  let diag (x:ℝ×Ω):E:=(x.1,(x.1,x.2))
  have dc:Continuous diag:=continuous_fst.prodMk (continuous_fst.prodMk continuous_snd)
  obtain ⟨v,B,vO,vZ,Bo,Yv,inside⟩:=mem_nhds_prod_iff'.mp future
  have dcent:diag (0,y₀)=x₀:=rfl
  let Eroom:Set E:=U∩P∩{z:E|z.1∈v}∩{z:E|z.2.2∈B}
  have er:IsOpen Eroom:=(((Uo.inter Po).inter (vO.preimage continuous_fst)).inter
    (Bo.preimage (continuous_snd.comp continuous_snd)))
  have xE:x₀∈Eroom:=⟨⟨⟨xU,xP⟩,vZ⟩,Yv⟩
  have toU:Eroom⊆U:=fun _ p=>p.1.1.1
  let sMap:↥Eroom→↥U:=fun z=>⟨z.val,toU z.property⟩
  have sC:Continuous sMap:=continuous_subtype_val.subtype_mk _
  obtain ⟨N,No,xN,NE,m,mp,k,kp',price⟩:=
    c30rTod5_a_completed_normal_corner_gives_a_true_balanced_clock_price_only_on_its_identical_positive_physical_wedge
      H F g Eroom er y₀ xE t ρ κ kp
      (GQ.comp ((sC.comp continuous_fst).prodMk continuous_snd))
      (GW.comp ((sC.comp continuous_fst).prodMk continuous_snd)) zero
      (fun z zE a b=>physical z (toU zE) a b)
      (fun z zE=>pP zE.1.1.2) (by
        intro r rp y hz
        exact inside (show (r,y)∈v×ˢB from ⟨hz.1.2,hz.2⟩) rp)
  have dct:Tendsto diag (𝓝 (0,y₀)) (𝓝 x₀):=dc.tendsto (0,y₀)
  obtain ⟨R,A,Ro,R0,Ao,A0,cover⟩:=mem_nhds_prod_iff'.mp
    (show diag ⁻¹' N∈𝓝 (0,y₀) from dct.eventually (No.mem_nhds xN))
  obtain ⟨ε,εp,inc⟩:=Metric.mem_nhds_iff.mp (Ro.mem_nhds R0)
  refine ⟨A,Ao,A0,ε,εp,m,mp,k,kp',?_⟩
  intro y yA r hr
  have rb:r∈Metric.ball (0:ℝ) ε:=by rw [mem_ball,dist_zero_right,Real.norm_of_nonneg hr.1.le]; exact hr.2
  have val:(r,y)∈diag ⁻¹' N:=cover (show (r,y)∈R×ˢA from ⟨inc rb,yA⟩)
  exact price r hr.1 y val
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_true_positive_clock_germ_in_its_completed_coordination_has_one_open_signed_angle_and_positive_diagonal_price
