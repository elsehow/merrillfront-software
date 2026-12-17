"""Transport retained reference observations through the selected native engine."""
from tools.runs import study_transport


def validate(artifact, completed):
    study_transport.request(['reference', 'validate'], dict(artifact=artifact, completed=completed))


def embedded(descriptor):
    return study_transport.request(['reference', 'embed'], descriptor)


def retained(directory, completed, *, required=False):
    if completed is None and not required:
        return None
    return study_transport.request(['reference', 'retain'],
                                   dict(directory=str(directory), completed=completed, required=required))
