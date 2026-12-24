import C30RSeatEndsAnActualSmoothLocalStationaryAffineCocycleIsJointlySmoothOnEveryWholeOrdinaryOrbitEvenWhenItsInvariantOpenBandIsNotCompactR2
import C30RSeatEndsNativeAffineGerms
open Set Filter Function
open scoped Manifold Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section

theorem actual_receiving_angular_and_affine_screen_germs_propagate_both_displacement_and_speed_jointly_to_every_real_time_on_the_original_open_band
    {A X:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][TopologicalSpace X][ChartedSpace A X]
    [IsManifold 𝓘(ℝ,A) ∞ X](P:ℝ→X→X)(C:ℝ→X→ℝ×ℝ)(pc:Continuous (fun z:ℝ×X=>P z.1 z.2))
    (grp:∀s t x,P (s+t) x=P s (P t x))(cp:∀s x,0<(C s x).2)
    (law:∀s t x,C (s+t) x=affinePairComposition (C s (P t x)) (C t x))
    (e:X→OpenPartialHomeomorph X A)(chosen:∀x,chartAt A x=e x ∧ e x x=0)
    (germ:∀x,∃(Z:ℝ×A→A)(a:ℝ×A→ℝ×ℝ),Z 0=0 ∧ ContDiffAt ℝ ∞ Z 0 ∧ ContDiffAt ℝ ∞ a 0 ∧
      ∀ᶠ w:ℝ×A in 𝓝 0,0<(a w).2 ∧ P w.1 ((e x).symm w.2)=(e x).symm (Z w) ∧
        C w.1 ((e x).symm w.2)=reverseRead (a w)):
    let I:=𝓘(ℝ,A);let J:=RModel.prod I
    ContMDiff J I ∞ (fun z:ℝ×X=>P z.1 z.2) ∧
      ContMDiff J (RModel.prod RModel) ∞ (fun z:ℝ×X=>C z.1 z.2):=by
  intro I J
  apply the_same_local_physical_stationary_affine_cocycle_has_all_its_space_and_time_derivatives_on_an_arbitrary_open_invariant_angular_band_without_compactness P C pc grp (fun s x=>(cp s x).ne') law
  intro n x
  let c:=e x;let E:=𝓘(ℝ,ℝ×A);let L:=RModel.prod RModel
  let j:=fun w:ℝ×X=>(w.1,c w.2)
  have xs:x∈c.source:=by change x∈(e x).source;rw [←(chosen x).1];exact mem_chart_source _ _
  have c₀:c x=0:=(chosen x).2
  have xt:(0:A)∈c.target:=c₀ ▸ c.map_source xs
  have src:∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),x),w.2∈c.source:=continuous_snd.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds xs)
  have coord(v:X)(h:v∈c.source):ContMDiffAt I I n c v:=by
    change ContMDiffAt I I n (e x) v
    change v∈(e x).source at h
    rw [←(chosen x).1] at h ⊢
    exact (contMDiffOn_chart (I:=I) (x:=x)).contMDiffAt ((chartAt _ x).open_source.mem_nhds h)
  have inv(v:A)(h:v∈c.target):ContMDiffAt I I n c.symm v:=by
    change ContMDiffAt I I n (e x).symm v
    change v∈(e x).target at h
    rw [←(chosen x).1] at h ⊢
    exact (contMDiffOn_chart_symm (I:=I) (x:=x)).contMDiffAt ((chartAt _ x).open_target.mem_nhds h)
  have js (w:ℝ×X)(h:w.2∈c.source):ContMDiffAt J E n j w:=by
    apply (contMDiffAt_prod_module_iff _).2
    exact ⟨contMDiffAt_fst,(coord _ h).comp w contMDiffAt_snd⟩
  have at₀:j (0,x)=(0:ℝ×A):=Prod.ext rfl c₀
  have jt:Tendsto j (𝓝 ((0:ℝ),x)) (𝓝 (0:ℝ×A)):=at₀ ▸ (js (0,x) xs).continuousAt.tendsto
  obtain ⟨Z,a,Z0,zs,as',exact'⟩:=germ x
  have zt:Tendsto Z (𝓝 0) (𝓝 (0:A)):=Z0 ▸ zs.continuousAt.tendsto
  have za:∀ᶠ w:ℝ×A in 𝓝 0,ContDiffAt ℝ n Z w:=(zs.of_le (by simp : (n:WithTop ENat)≤∞)).eventually (by simp)
  have aa:∀ᶠ w:ℝ×A in 𝓝 0,ContDiffAt ℝ n a w:=(as'.of_le (by simp : (n:WithTop ENat)≤∞)).eventually (by simp)
  have exact₀:∀ᶠ w:ℝ×X in 𝓝 ((0:ℝ),x),P w.1 w.2=c.symm (Z (j w)) ∧ C w.1 w.2=reverseRead (a (j w)):=by
    filter_upwards [src,jt.eventually exact'] with w h v
    have v':P w.1 (c.symm (c w.2))=c.symm (Z (j w)) ∧ C w.1 (c.symm (c w.2))=reverseRead (a (j w)):=v.2
    rwa [c.left_inv h] at v'
  filter_upwards [src,jt.eventually za,jt.eventually aa,jt.eventually exact', (zt.comp jt).eventually (c.open_target.mem_nhds xt),eventually_eventually_nhds.mpr exact₀] with w h cZ cA pay inside eq
  have zreg:ContMDiffAt E I n Z (j w):=contMDiffAt_iff_contDiffAt.mpr cZ
  have areg:ContMDiffAt E 𝓘(ℝ,ℝ×ℝ) n a (j w):=contMDiffAt_iff_contDiffAt.mpr cA
  have zr:ContMDiffAt J I n (c.symm∘(Z∘j)) w:=(inv _ inside).comp w (zreg.comp w (js w h))
  have pair:= (contMDiffAt_prod_module_iff _).mp (areg.comp w (js w h))
  have rr:ContMDiffAt J L n (fun v:ℝ×X=>reverseRead (a (j v))) w:=
    (pair.1.neg.mul pair.2).prodMk (pair.2.inv₀ pay.1.ne')
  exact ⟨zr.congr_of_eventuallyEq (eq.mono (fun _ v=>v.1)),rr.congr_of_eventuallyEq (eq.mono (fun _ v=>v.2))⟩

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.actual_receiving_angular_and_affine_screen_germs_propagate_both_displacement_and_speed_jointly_to_every_real_time_on_the_original_open_band
