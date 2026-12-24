import C30RSeatEndsTheSameUnitCountedOrdinaryExponentialAtPositiveGravityHasItsOwnSmoothTwoAxisMetricAndFaradayModelWithTheActualExteriorQuadrantAndTheOriginalLabelledClockR2
open Set Filter Function Topology Matrix
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod3.RestHarmonic Tod3.StationaryTransform Tod4 WedgeEdge
noncomputable section
set_option maxHeartbeats 0

theorem the_genuine_coordinate_derivative_of_a_differentiable_scalar_is_zero_if_its_actual_coordinate_line_has_constant_germ
 (f:SpaceTimeModel→ℝ)(x:SpaceTimeModel)(k:Ix4)(df:DifferentiableAt ℝ f x)
 (flat:∀ᶠ t:ℝ in 𝓝 0,f (x+t • eAxis k)=f x):chartPartial f x k=0:=by
 let L:=ContinuousLinearMap.toSpanSingleton ℝ (eAxis k)
 let F:=fun t:ℝ=>x+t • eAxis k
 have dF:HasDerivAt F (eAxis k) 0:=by
   have g:=(L.hasFDerivAt (x:=(0:ℝ))).const_add x
   simpa [L,F] using g.hasDerivAt
 have h:F 0=x:=by simp [F]
 have D₀:HasFDerivAt f (fderiv ℝ f x) (F 0):=by rw [h];exact df.hasFDerivAt
 have d:HasDerivAt (f ∘ F) (chartPartial f x k) 0:=D₀.comp_hasDerivAt 0 dF
 have e:HasDerivAt (f ∘ F) 0 0:=(hasDerivAt_const (0:ℝ) (f x)).congr_of_eventuallyEq flat
 exact d.unique e

/-- In the actual written normal form at A=B=0 the two lower angular
Koszul entries have zero projection onto *both* null directions.  The
only derivative information used is that the angular metric is the
same on its two axes; the mixed entries are computed from this G. -/
theorem both_true_normal_connection_components_of_the_angular_zero_section_vanish_for_the_same_completed_nondegenerate_metric
 (κ T:ℝ)(G:Cov2)(O:Set SpaceTimeModel)(x:SpaceTimeModel)
 (xa:x 0=0)(xb:x 1=0)(det:(G x).det≠0)
 (ng:ActualRegisteredNormalFormOfTheCompletedArm κ T G O)
 (diff:∀a b,DifferentiableAt ℝ (fun z=>G z a b) x)
 (cut:∀n:Ix4,n=0∨n=1→∀i j:Ix4,(i=2∨i=3)→(j=2∨j=3)→
   ∀ᶠ s:ℝ in 𝓝 0,G (x+s • eAxis n) i j=G x i j):
 ∀ i j:Ix4,(i=2∨i=3)→(j=2∨j=3)→christoffel G x 0 i j=0 ∧ christoffel G x 1 i j=0:=by
 obtain ⟨f,h,γ,read,_,_,sym⟩:=ng
 have rb(z:SpaceTimeModel)(j:Ix4):G z 1 j=(if j=0 then (1:ℝ)/2 else 0):=by rw [read];exact (gnc_actual_corner_metric_B_row_is_constant κ T f h γ z j).1
 have ra(z:SpaceTimeModel)(zb:z 1=0)(j:Ix4):G z 0 j=(if j=1 then (1:ℝ)/2 else 0):=by
   have b:axisRead 1 z=0:=zb
   rw [read];fin_cases j <;> simp [gncActualCompletedMetricMatrix,gncActualCompletedMetricValue,gncActualCornerReadVelocity,gncQuadrantMetricValue,eAxis,b]
 have diag(a b:Ix4):(∑k:Ix4,G x a k*(G x)⁻¹ k b)=(1:Matrix Ix4 Ix4 ℝ) a b:=
    congrArg (fun M:Matrix Ix4 Ix4 ℝ=>M a b) (Matrix.mul_nonsing_inv (G x) (isUnit_iff_ne_zero.mpr det))
 have inv0(j:Ix4):(G x)⁻¹ 0 j=(if j=1 then (2:ℝ) else 0):=by
   have z:=diag 1 j
   simp [rb,ite_mul,Matrix.one_apply,eq_comm] at z
   by_cases eq:j=1 <;> simp [eq] at z ⊢ <;> linarith only [z]
 have inv1(j:Ix4):(G x)⁻¹ 1 j=(if j=0 then (2:ℝ) else 0):=by
   have z:=diag 0 j
   simp [ra x xb,ite_mul,Matrix.one_apply,eq_comm] at z
   by_cases eq:j=0 <;> simp [eq] at z ⊢ <;> linarith only [z]
 have line(s:ℝ)(i j:Ix4):(x+s • eAxis i) j=x j+s*(if j=i then 1 else 0):=rfl
 have der(n i j:Ix4)(hn:n=0∨n=1)(hi:i=2∨i=3)(hj:j=2∨j=3):
   chartPartial (fun z=>G z n j) x i=0:=by
   apply the_genuine_coordinate_derivative_of_a_differentiable_scalar_is_zero_if_its_actual_coordinate_line_has_constant_germ _ _ _ (diff n j)
   filter_upwards with s
   rcases hn with rfl|rfl
   · have zz:(x+s • eAxis i) 1=0:=by rcases hi with rfl|rfl <;> simp [line,xb]
     rw [ra _ zz,ra _ xb]
   · rw [rb,rb]
 intro i j hi hj
 have low(n:Ix4)(hn:n=0∨n=1):chartPartial (fun z=>G z n j) x i+chartPartial (fun z=>G z n i) x j-chartPartial (fun z=>G z i j) x n=0:=by
   have ee:=the_genuine_coordinate_derivative_of_a_differentiable_scalar_is_zero_if_its_actual_coordinate_line_has_constant_germ _ _ _ (diff i j) (cut n hn i j hi hj)
   rw [der n i j hn hi hj,der n j i hn hj hi,ee];ring
 constructor
 · unfold christoffel
   simp [inv0,ite_mul,low 1 (Or.inr rfl)]
 · unfold christoffel
   simp [inv1,ite_mul,low 0 (Or.inl rfl)]

/-- The trace premise above is paid for the ordinary positive-gravity
end by the actual two physical axes: both return the same original
time-zero angular metric at the same fixed angular foot. -/
theorem the_unchanged_electrovac_angular_metric_on_both_axes_of_the_true_completed_normal_room_makes_its_zero_section_totally_geodesic
 (κ T:ℝ)(G γ:Cov2)(U:TopologicalSpace.Opens SpaceTimeModel)(x:SpaceTimeModel)(hx:x∈U)
 (xa:x 0=0)(xb:x 1=0)(det:(G x).det≠0)
 (ng:ActualRegisteredNormalFormOfTheCompletedArm κ T G U)
 (sm:∀i j,ContDiffOn ℝ ∞ (fun z=>G z i j) U)
 (screen:∀z∈U,z 0=0∨z 1=0→let w:=gncActualMeanSmoothQuadrantCore κ z
   G z 2 2=γ w 2 2 ∧ G z 2 3=γ w 2 3 ∧ G z 3 3=γ w 3 3):
 ∀i j:Ix4,(i=2∨i=3)→(j=2∨j=3)→christoffel G x 0 i j=0 ∧ christoffel G x 1 i j=0:=by
 have sym:=ng
 obtain ⟨_,_,_,_,_,_,same⟩:=sym
 apply both_true_normal_connection_components_of_the_angular_zero_section_vanish_for_the_same_completed_nondegenerate_metric κ T G U x xa xb det ng
 · exact fun i j=>((sm i j).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
 · intro n hn i j hi hj
   let F:=fun t:ℝ=>x+t • eAxis n
   have f:ContinuousAt F 0:=by unfold F;fun_prop
   have iz:F 0=x:=by simp [F]
   have inside:∀ᶠ s:ℝ in 𝓝 0,F s∈U:=f.tendsto (U.isOpen.mem_nhds (iz.symm ▸ hx))
   have read(s:ℝ)(k:Ix4):axisRead k (F s)=x k+s*(if k=n then 1 else 0):=rfl
   have cor(s:ℝ):gncActualMeanSmoothQuadrantCore κ (F s)=gncActualMeanSmoothQuadrantCore κ x:=by
     rcases hn with rfl|rfl <;> simp [gncActualMeanSmoothQuadrantCore,read,show axisRead 0 x=0 from xa,show axisRead 1 x=0 from xb,xa,xb] <;> rfl
   have axes(s:ℝ):(F s) 0=0∨(F s) 1=0:=by
     rcases hn with rfl|rfl
     · right;change axisRead 1 (F s)=0;simp [read,xb]
     · left;change axisRead 0 (F s)=0;simp [read,xa]
   have origin:=screen x hx (Or.inl xa)
   filter_upwards [inside] with s hs
   have along:=screen (F s) hs (axes s)
   dsimp only at origin along
   rw [cor] at along
   change G (F s) i j=G x i j
   rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
   · exact along.1.trans origin.1.symm
   · exact along.2.1.trans origin.2.1.symm
   · rw [same (F s) 3 2,same x 3 2];exact along.2.1.trans origin.2.1.symm
   · exact along.2.2.trans origin.2.2.symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_unchanged_electrovac_angular_metric_on_both_axes_of_the_true_completed_normal_room_makes_its_zero_section_totally_geodesic
