import AVCheck.CertificateR4
import AVCheck.ActualCanonicalTop
import AVCheck.ActualExchangeChambers
import AVCheck.ActualFinalAssembly
import AVCheck.ActualHighExchangePath
import AVCheck.ActualHighIdentification
import AVCheck.ActualMovingContour
import AVCheck.ActualPeriodBasis
import AVCheck.ActualPeriodBasisBridge
import AVCheck.ActualPeriodContraction
import AVCheck.ActualPeriodCoordinates
import AVCheck.ActualPeriodDilation
import AVCheck.ActualPeriodTop
import AVCheck.ActualTransportODE

/-! R5 actual period and geometry certificate. The global period
basis is reduced to the actual shrinking-ray asymptotics; the
exchange transport uses actual path ODE and chamber coefficients;
the five level branches and DS tests follow from explicit source
inputs. This is a staged internal proof certificate, not an assertion
that all Appendix data and cited literature are formally proved. -/
