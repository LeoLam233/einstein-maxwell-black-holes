#!/usr/bin/env python3
"""Recombine the actual proof terms with a stronger shared existential.
Invoke from the pinned release directory. Output is written outside it.
Source lines in comments below are 1-based, endpoints included.
"""
import hashlib, pathlib, sys
P=pathlib.Path
def read(name):
    return (P('proof')/(name+'.lean')).read_text(encoding='utf8').splitlines()
def take(ls,i,j):return '\n'.join(ls[i-1:j])+'\n'
end=read('C30RTod6TheOriginalExteriorMeetsAllItsFiniteFacesChargedCylindersAndItsHarmonicEndOnTheSameUncutHorizontalSection')
dirac=read('C30RSeatSpin/OriginalPhysicalTheSameBareClosedEndExteriorProducesItsActualMeasuredDiracEqualityInItsOriginalUnitClock')
bridge=read('C30RTod5WithTheActualMeasuredDiracEqualityTheOriginalClosedEndRosterClassifiesTheGenuineExteriorInItsOwnOriginalClockR3')
def renamed(t):
    return t.replace('C30RTod6AllMeasuredBoundaryRegimesLiveOnOneAndTheSameOriginalGaussSectionAndOneRimRoster','AuditJointGeometry').replace('C30RTod6TheActualExteriorPossessesEveryOriginalHorizontalEndEstimateAtOnce','AuditJointEndData')
out="""import C30RPublishedAndActualSectionEndAcceptance
/- Additional check for the 2026-12-23 release. One elimination of the Gauss book.
   The two end estimates, the actual measured equality and the identifying
   alternative below use one and the same theta, B, Ef, Zf, G, w, mark, ... .
   Reuses and retypes excerpts of the user-supplied proofs. See combine.py. -/
"""+take(end,12,30)+"""
set_option maxRecDepth 24000
set_option maxHeartbeats 0

"""+renamed(take(end,33,108))+"""             (∃(t Scal:Q→ℝ)(G:ActualUnreflectedPhysicalPairedGeometry t Scal Ef Zf)
                 (G₁:ActualHorizontalPairedFirstGeometry G)(F:ActualC30RMarkedSpinLift A),
                 (∀p,Scal p=actualNativeFullScalarCurvature (A.metric p) (A.chart p p)) ∧
                 (∀q,(G.S q).n= -met (z q) (η (z q)) (N.a⁻¹ • H.T (z q)) ∧
                         (G.S q).p= -(knActualDiracSecondPotentialOnTheGenuineSection H N σ q).re) ∧
                 (∀q,ActualRegisteredValuesAndFourRowsInTheSameChamber H N σ A θ q
                   (G.S q) (G₁.K q) (G.fE q) (G.X q) (G.db q) (G.b q)) ∧
                 (∀p y,y∈(A.chart p).target→F.coframe p y=actualPhysicalOrientedSpinCoframe (G.sigma p) (A.metric p y)) ∧
                 C30RTod5ActualMeasuredDiracEqualityOnThisOriginalGaussAtlas A G) ∧
             (let β:=Real.sqrt (Complex.normSq c)
              let p:=knActualPhysicalOriginalRadialPotential H N
              let n:=c30rTod2ActualFinalCanonicalGaussKillingLapse N Qe w
              ∃d:ℝ,0≤d ∧ (∀q,p q^2-n q^2=d^2 ∧ 0<p q) ∧
               ((1-β^2-d^2≠0 ∨ 0<d) → (∃! _i:I,True) ∧
                 ∃k':KNParameters,k'.mass=N.sameADMMass ∧ k'.outerRadius=N.sameADMMass+N.sameADMMass*d ∧
                   (k'.degenerate↔d=0) ∧ k'.electric*Real.cos θ=eQ ∧ k'.electric*Real.sin θ=mQ ∧
                   MatchesElectricKNAt H k' N.a⁻¹ θ ∧ ExteriorClassificationConclusion H) ∧
               ((¬(1-β^2-d^2≠0 ∨ 0<d)) →
                 ∃(k:ℕ)(_mark:Fin k≃I)(P:MPCenters k)(J:ChartDiffeo H.outside (MPregion P))(φ:ℝ),
                   (φ=θ ∨ φ= -θ) ∧ MatchesMPInAt H P N.a⁻¹ φ J ∧ ExteriorClassificationConclusion H) ∧
               ExteriorClassificationConclusion H) ∧
"""+renamed(take(end,109,180))+"""
theorem audit_one_elimination
"""+take(dirac,37,38)+"""    ExteriorClassificationConclusion H ∧ AuditJointEndData H τ:=by
"""+take(dirac,40,320)+take(end,302,309)+"""  have measured : C30RTod5ActualMeasuredDiracEqualityOnThisOriginalGaussAtlas B G :=
    ⟨defect,bound,improved⟩
"""+take(bridge,184,188).replace('reg phase cc','reg θphase cc')+"""  refine ⟨done,?_⟩
"""+take(dirac,321,323)+take(end,310,318)+"""  · refine ⟨fin,θ,B,Ef,Zf,P',η,TF,θphase,qE,qM,lift,form,uη,oη,pη,ef,zf,?_,?_,faces,?_,outer⟩
    · exact ⟨_,_,G,G₁,F,scalar,fun q=>⟨lap q,pot q⟩,book,coframe,measured⟩
    · refine ⟨d,d0,commonGap,?_,?_,done⟩
      · intro hd
        obtain ⟨⟨v,_,one⟩,matchedModel⟩:=kn hd
        refine ⟨⟨mark v,trivial,?_⟩,matchedModel⟩
        intro i _
        exact (mark.apply_symm_apply i).symm.trans (congrArg mark (one (mark.symm i) trivial))
      · intro hd
        obtain ⟨cent,iso,angle,price⟩:=mp hd
        exact ⟨n,mark,cent,iso,angle,price⟩
"""+take(end,320,326)+"""
theorem audit_joint_from_original
"""+take(end,330,330)+"""    ExteriorClassificationConclusion H ∧
"""+renamed(take(end,331,341))+"""  obtain ⟨classified,joint⟩:=audit_one_elimination H' τ book
  have recovered:=c30rTod5_the_actual_complete_exterior_classification_in_its_positive_ADM_clock_returns_to_the_same_original_spacetime_with_the_same_mass_charges_and_end_count
     H D.a⁻¹ (inv_pos.mpr D.a0) classified
  exact ⟨recovered,z₀,Qe,D,oe,ea,eb,et,gg,ff,tt,ι,cut,cnt,doc,normal,every,joint⟩

#print axioms audit_one_elimination
#print axioms audit_joint_from_original
#check audit_joint_from_original
end
end EMClassification.Tod4
"""
assert out.count(':=solved')==1 and out.count(':=gauss')==1
assert 'reg θphase cc' in out and 'refine ⟨T,tS,clock' in out
p=P(sys.argv[1])
p.write_bytes(out.encode())
print('new additional check',len(out.splitlines()),hashlib.sha256(out.encode()).hexdigest(),p)
